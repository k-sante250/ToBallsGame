extends Node2D

const MASS = 0.72
const BALL_RADIUS = 19.0
const BALL_DIAMETER = BALL_RADIUS*2.0
const CORE_CONTACT = 21.0+BALL_RADIUS
const ROPE_CLEARANCE = BALL_RADIUS+1.0
const ROPE_WIDTH = 3.0
const GRAZE_RADIUS = 21.0+ROPE_WIDTH*0.5
const GRAZE_MIN_SPEED = 90.0
const GRAZE_SPEED_STEP = 140.0
const GRAZE_MAX_DAMAGE = 6
const GRAZE_COOLDOWN = 0.6
const BALL_DRAG = 0.28
const IDLE_DRAG = 5.5
const ROPE_SETTLE_TIME = 0.15
const BALL_SPEED_GAIN = 1350.0
const LENGTH = 138.0
const MAX_LENGTH = LENGTH*3.5
const RECALL_TIME = 0.40
const RETURN_DISTANCE = 80.0
const LINKS = 17
const PLAYER_SPEED = 355.0
const BOT_SPEED = 251.0
const START_FRACTION = 0.65
const RAMP_TIME = 0.075
const BRAKE_TIME = 0.04
const MAX_KNOCKBACK = 820.0
const KNOCKBACK_DECAY = 12.5
const CENTER = Vector2(640,398)
const FIELD = Rect2(24,78,1232,632)
const BODY_MIN = FIELD.position + Vector2(21,21)
const BODY_MAX = FIELD.end - Vector2(21,21)
const ROPE_MIN = FIELD.position + Vector2(2,2)
const ROPE_MAX = FIELD.end - Vector2(2,2)
const SCREEN_CENTER = Vector2(640,380)
const CAMERA_ZOOM = 1.35
const INK = Color("293541")
const MUTED = Color("586a76")
const XP_COLOR = Color("64d99c")
const XP_COUNT = 42
const XP_RADIUS = 6.0
const PICKUP_RADIUS = 21.0+XP_RADIUS
const BLOCK_COUNT = 5
const BLOCK_HP = 250
const GEM_RADIUS = 34.0
const GEM = [Vector2(0,-34),Vector2(22,-15),Vector2(22,15),
	Vector2(0,34),Vector2(-22,15),Vector2(-22,-15)]
const BLOCK_XP = 15
const BLOCK_CONTACT_DAMAGE = 6
const BLOCK_RESPAWN = 8.0
const COLORS = [Color("29bafe"),Color("fc6472"),Color("ff9448"),Color("ad82ef"),Color("ee79c9")]
const SPAWNS = [CENTER,Vector2(218,212),Vector2(1062,212),Vector2(218,576),Vector2(1062,576)]
var font = SystemFont.new()
var units = []
var hits = []
var crystals := PackedVector2Array()
var crystal_angles := PackedFloat32Array()
var pickups := []
var blocks := []
var active = false
var paused = false
var solo = false
var elapsed = 0.0
var deaths = 0
var top_speed = 0
class XPBlock:
	var p: Vector2
	var angle := 0.0
	var hp := BLOCK_HP
	var respawn_at := 0.0
	var flash_until := 0.0
	var body_ready := {}
	var ball_ready := {}
	var rope_ready := {}

class Unit:
	var still_time := 0.0
	var rope_rest := 0.0
	var recalling := false
	var recall_age := 0.0
	var recall_axis := Vector2.RIGHT
	var hurt_at := -1.0
	var id:int
	var p:Vector2
	var v:Vector2
	var drive := Vector2.ZERO
	var knockback := Vector2.ZERO
	var b:Vector2
	var w:Vector2
	var hp = 100
	var kills = 0
	var xp := 0
	var dead = 0.0
	var guard = 0.0
	var flash = 0.0
	var rope := PackedVector2Array()
	var previous := PackedVector2Array()
	var curve := PackedVector2Array()
	var last_curve := PackedVector2Array()
	var curve_dt := 0.0
	var graze_bounds := Rect2()
	var graze_ready := {}

	func spawn(pos):
		still_time = 0.0
		rope_rest = 0.0
		recalling = false
		recall_age = 0.0
		hurt_at = -1.0
		p = pos
		v = Vector2.ZERO
		drive = Vector2.ZERO
		knockback = Vector2.ZERO
		var initial_dir := Vector2.RIGHT if id == 0 else p.direction_to(CENTER)
		if initial_dir.is_zero_approx():
			initial_dir = Vector2.from_angle(id*PI/2)
		b = p + initial_dir*LENGTH
		w = Vector2.ZERO
		dead = 0
		hp = 100
		flash = 0
		graze_ready.clear()
		rope.resize(LINKS+1)
		for i in LINKS+1:
			rope[i] = p.lerp(b, float(i)/LINKS)
		previous = rope.duplicate()
		update_curve()

	# Rendering and contact checks share the same rounded path.
	func update_curve(dt: float = 0.0):
		# Swap buffers. A spawn has no motion sample until the next physics step.
		var buffer := last_curve
		last_curve = curve
		curve = buffer
		curve_dt = dt
		curve.resize((LINKS-1)*3+2)
		curve[0] = p
		var bounds := Rect2(p,Vector2.ZERO).expand(b)
		for i in range(1,LINKS):
			var knot := rope[i]
			bounds = bounds.expand(knot)
			var left := (knot+rope[i-1])*0.5
			var right := (knot+rope[i+1])*0.5
			for j in 3:
				var f := j/3.0
				curve[1+3*(i-1)+j] = left.lerp(knot,f).lerp(knot.lerp(right,f),f)
		curve[-1] = b
		graze_bounds = bounds.grow(GRAZE_RADIUS+0.01)

	# The end-to-end spring drives gameplay. The lighter links carry their
	# own momentum between the two anchors, including after collisions.
	func solve_rope(dt: float):
		# Measure actual anchor motion, including collisions and recall. Once
		# both ends stop, keep the relaxed shape instead of re-solving it.
		var speed := maxf(p.distance_to(rope[0]),b.distance_to(rope[-1]))/dt
		if not recalling and speed==0.0:
			if rope_rest>=ROPE_SETTLE_TIME: return
			rope_rest += dt
			if rope_rest>=ROPE_SETTLE_TIME:
				previous = rope.duplicate()
				curve_dt = 0.0
				return
		else:
			rope_rest = 0.0
		var drift := exp(-lerpf(38.0,8.0,smoothstep(0.0,200.0,speed))*dt)
		var target := maxf(LENGTH, p.distance_to(b))/LINKS
		var axis := p.direction_to(b)
		var side := axis.orthogonal()
		var closing := maxf(0, (v-w).dot(axis))
		for i in range(1,LINKS):
			var here := rope[i]
			var motion := (here-previous[i])*drift
			previous[i] = here
			# Small lateral imperfection lets even a straight-on stop buckle.
			if closing > 15.0 and absf((here-p).dot(side)) < 2:
				motion += -side * sin(PI*i/LINKS) * minf(0.16,closing*dt*0.07) * (1 if id%2==0 else -1)
			rope[i] = here + motion
		rope[0] = p
		rope[LINKS] = b
		# Light bending resistance spreads tight folds over adjacent links.
		for i in range(1,LINKS):
			rope[i] = rope[i].lerp((rope[i-1]+rope[i+1])*0.5,0.40)
		for k in 7:
			for j in LINKS:
				var i := j if k%2==0 else LINKS-1-j
				var span := rope[i+1]-rope[i]
				var length_now := span.length()
				var correction := span*(1.0-target/maxf(0.001,length_now))
				if i>0:
					rope[i] += correction*(1.0 if i==LINKS-1 else 0.5)
				if i<LINKS-1:
					rope[i+1] -= correction*(1.0 if i==0 else 0.5)
			# A minimum two-link span limits kinks without fixing any bend point.
			for i in range(1,LINKS):
				var chord := rope[i+1]-rope[i-1]
				var gap := chord.length()
				if gap < 1.959*target:
					var push := chord * (1.959*target/maxf(gap,0.001)-1.0)
					if i>1: rope[i-1] -= push*(1.0 if i==LINKS-1 else 0.5)
					if i<LINKS-1: rope[i+1] += push*(1.0 if i==1 else 0.5)
			# The core can pass through its own tether.
			for i in range(1,LINKS):
				var pos := rope[i]
				if i<=LINKS-3 and pos.distance_squared_to(b)<ROPE_CLEARANCE*ROPE_CLEARANCE:
					pos = b+b.direction_to(pos)*ROPE_CLEARANCE
				rope[i] = pos.clamp(ROPE_MIN,ROPE_MAX)
		# Length and bend corrections can feed energy back into loose folds.
		# Fade out that motion without letting go of either anchor.
		if speed<140.0 and not recalling:
			var max_step := (1.65*speed+32.0*(1.0-rope_rest/ROPE_SETTLE_TIME))*dt
			for i in range(1,LINKS):
				rope[i] = previous[i].move_toward(rope[i],max_step)
		update_curve(dt)

func _ready():
	font.font_names = PackedStringArray(["Microsoft YaHei","SimHei","Noto Sans CJK SC"])
	font.font_weight = 700
	reset()

func reset():
	units.clear()
	hits.clear()
	crystals.clear()
	crystal_angles.clear()
	pickups.clear()
	blocks.clear()
	active = false
	paused = false
	elapsed = 0
	deaths = 0
	top_speed = 0
	for i in range(1 if solo else 5):
		var a = Unit.new()
		a.id = i
		a.spawn(SPAWNS[i])
		units.append(a)
	for i in BLOCK_COUNT:
		var block := XPBlock.new()
		place_block(block)
		blocks.append(block)
	for i in XP_COUNT:
		crystals.append(new_crystal())
		crystal_angles.append(randf()*TAU)

func place_block(block: XPBlock):
	# Leave room to pass between a block and a wall, and protect spawn lanes.
	for attempt in 160:
		var pos := Vector2(randf_range(FIELD.position.x+86,FIELD.end.x-86),
			randf_range(FIELD.position.y+86,FIELD.end.y-86))
		if not block_space_clear(pos): continue
		block.p = pos
		block.angle = randf()*TAU
		block.hp = BLOCK_HP
		block.flash_until = 0.0
		block.body_ready.clear()
		block.ball_ready.clear()
		block.rope_ready.clear()
		return
	# Retry later if all sampled spots were occupied.
	block.hp = 0
	block.respawn_at = elapsed+0.5

func block_space_clear(pos: Vector2) -> bool:
	if not active:
		var screen_pos := SCREEN_CENTER+(pos-CENTER)*CAMERA_ZOOM
		if Rect2(404,164,472,144).has_point(screen_pos) or Rect2(350,492,580,166).has_point(screen_pos):
			return false
	for spot in SPAWNS:
		var end: Vector2 = spot+(Vector2.RIGHT if spot==CENTER else spot.direction_to(CENTER))*LENGTH
		if pos.distance_to(Geometry2D.get_closest_point_to_segment(pos,spot,end))<79: return false
		if pos.distance_to(spot+Vector2.RIGHT*LENGTH)<65: return false
	for other in blocks:
		if other.hp>0 and pos.distance_to(other.p)<164: return false
	for a in units:
		if a.dead<=0 and (pos.distance_to(a.p)<105 or pos.distance_to(a.b)<80): return false
	for point in crystals:
		if pos.distance_to(point)<52: return false
	return true

func new_crystal() -> Vector2:
	# Sample open space, keeping crystals reachable and separated.
	var best := CENTER
	var widest := -1.0
	for attempt in 48:
		var pos := Vector2(randf_range(BODY_MIN.x,BODY_MAX.x),randf_range(BODY_MIN.y,BODY_MAX.y))
		var gap := INF
		for a in units:
			if a.dead<=0:
				gap = minf(gap,pos.distance_squared_to(a.p))
				gap = minf(gap,pos.distance_squared_to(a.b))
		for point in crystals:
			gap = minf(gap,pos.distance_squared_to(point))
		for block in blocks:
			if block.hp>0: gap = minf(gap,pos.distance_squared_to(block.p))
		if gap>=64*64: return pos
		if gap>widest:
			widest = gap
			best = pos
	return best

func collect_xp():
	for i in crystals.size():
		var pos := crystals[i]
		var closest: Unit = null
		var nearest := PICKUP_RADIUS*PICKUP_RADIUS
		for a in units:
			if a.dead>0: continue
			var dist := pos.distance_squared_to(a.p)
			if dist<=nearest:
				nearest = dist
				closest = a
		if closest!=null:
			closest.xp += 1
			pickups.append([pos,elapsed,closest.id,1])
			crystals[i] = new_crystal()
			crystal_angles[i] = randf()*TAU
	while not pickups.is_empty() and elapsed-pickups[0][1]>=0.48:
		pickups.pop_front()

func _input(e):
	if e is InputEventKey and e.pressed and not e.echo:
		match e.keycode:
			KEY_R: reset()
			KEY_TAB:
				solo = not solo
				reset()
			KEY_SPACE, KEY_P, KEY_ESCAPE:
				if active: paused = not paused
			KEY_F11:
				var win = get_window()
				win.mode = Window.MODE_WINDOWED if win.mode == Window.MODE_FULLSCREEN else Window.MODE_FULLSCREEN

func control():
	return Vector2(int(Input.is_key_pressed(KEY_D) or Input.is_key_pressed(KEY_RIGHT))-int(Input.is_key_pressed(KEY_A) or Input.is_key_pressed(KEY_LEFT)),int(Input.is_key_pressed(KEY_S) or Input.is_key_pressed(KEY_DOWN))-int(Input.is_key_pressed(KEY_W) or Input.is_key_pressed(KEY_UP))).normalized()

func bot(a):
	var goal = CENTER
	var best = INF
	for other in units:
		if other == a or other.dead > 0: continue
		var d = a.p.distance_to(other.p)
		if d < best:
			best = d
			goal = other.p + other.v*0.14
	var angle = elapsed*3.9 + a.id*2.3
	var offset = Vector2.from_angle(angle if a.id%2 else -angle)*97
	return goal+offset-a.p

func wall(p,v,r):
	for i in 2:
		var lo = FIELD.position[i]+r
		var hi = FIELD.end[i]-r
		if p[i]<lo or p[i]>hi:
			v[i] = absf(v[i])*0.72*(1 if p[i]<lo else -1)
			p[i] = clampf(p[i],lo,hi)
	return [p,v]

# A taut cord pulling into a solid face must guide the ball around the
# obstacle. Follow existing tangential motion, or pick the nearer edge.
func slide_direction(a: Unit,toward: Vector2,normal: Vector2,offset: Vector2) -> Vector2:
	var tangent := normal.orthogonal()
	var along := a.w.dot(tangent)
	if absf(along)<16.0:
		along = offset.dot(tangent)+toward.dot(tangent)*12.0
	return tangent*(-1.0 if along<0.0 else 1.0)

func pull_direction(a: Unit,toward: Vector2) -> Vector2:
	for block in blocks:
		if block.hp<=0: continue
		var offset: Vector2 = a.b-block.p
		var face := block_push(offset,BALL_RADIUS+2.0,block.angle).normalized()
		if toward.dot(face)<-0.05 and a.w.dot(face)<20.0:
			return slide_direction(a,toward,face,offset)
	for other in units:
		if other==a or other.dead>0: continue
		for center: Vector2 in [other.p] if other.recalling else [other.p,other.b]:
			var offset := a.b-center
			var radius := CORE_CONTACT if center==other.p else BALL_DIAMETER
			if offset.length_squared()>(radius+2.0)*(radius+2.0): continue
			var normal := offset.normalized()
			if toward.dot(normal)<-0.05 and a.w.dot(normal)<20.0:
				return slide_direction(a,toward,normal,offset)
	return toward

func move_unit(a: Unit,axis: Vector2,dt: float):
	a.guard = maxf(0,a.guard-dt)
	a.flash = maxf(0,a.flash-dt)
	# Redirect steering immediately. Impact momentum decays independently.
	var speed := PLAYER_SPEED if a.id==0 else BOT_SPEED
	var direction: Vector2 = axis.normalized()
	if direction == Vector2.ZERO:
		a.drive = a.drive.move_toward(Vector2.ZERO, speed*dt/BRAKE_TIME)
	else:
		var start := speed*START_FRACTION
		var forward: float = a.drive.dot(direction)
		var gain := (speed-start)*dt/RAMP_TIME
		a.drive = direction*clampf(forward+gain,start,speed)
	a.v = a.drive+a.knockback
	var next_p = (a.p+a.v*dt).clamp(BODY_MIN,BODY_MAX)
	for i in 2:
		if (next_p[i] == BODY_MIN[i] and a.v[i]<0) or (next_p[i] == BODY_MAX[i] and a.v[i]>0):
			a.v[i] = 0.0
			a.knockback[i] = 0.0
	a.knockback *= exp(-KNOCKBACK_DECAY*dt)
	if a.knockback.length_squared()<4.0: a.knockback = Vector2.ZERO
	if a.recalling:
		a.still_time = 0.0
		a.p = next_p
		return
	# Only the tether pulls the owner's ball. The core passes through it.
	# Limit speed gain, not direction changes, so the rope can still turn a swing.
	var speed_budget := a.w.length() + BALL_SPEED_GAIN*dt
	# Preserve the first swing after release. Add friction only if the core
	# stays put, and drop it immediately on movement or knockback.
	a.still_time = a.still_time+dt if a.v.length_squared()<1.0 else 0.0
	var rest := smoothstep(0.25,0.65,a.still_time)
	a.w *= exp(-(BALL_DRAG+IDLE_DRAG*rest)*dt)
	# The tether can pull but never pushes when slack.
	var delta_p = a.b-a.p
	var length_now = delta_p.length()
	if length_now > LENGTH:
		var n = delta_p/length_now
		# Increase stiffness only beyond 20% stretch on fast swings.
		var stretch = length_now-LENGTH
		var extra = maxf(0,stretch-LENGTH*0.2)
		# Ease the snap as the tether contracts, without braking sideways swings.
		var radial = (a.w-a.v).dot(n)
		var pull = maxf(0,stretch*138 + extra*extra*17 + radial*6.8)
		# Taper the pull while the ball catches up, even after a long stretch.
		var sideways = absf((a.w-a.v).cross(n))
		pull *= clampf(1.0+radial/(55.0+0.55*sideways),0.0,1.0)
		if pull>0:
			var impulse: Vector2 = pull_direction(a,-n)*pull*dt
			a.w = (a.w + impulse/MASS).limit_length(speed_budget)
	if rest>0 and a.w.length_squared()<16.0 and length_now<=LENGTH+0.25:
		a.w = Vector2.ZERO
	a.p = next_p
	var ball = wall(a.b+a.w*dt,a.w,BALL_RADIUS)
	a.b = ball[0]
	a.w = ball[1]

func strike(a,t):
	if a==t or a.recalling: return
	if a.b.distance_squared_to(t.p)>CORE_CONTACT*CORE_CONTACT: return
	var n = a.b.direction_to(t.p)
	var closing = (a.w-t.v).dot(n)
	a.b = t.p-n*CORE_CONTACT
	if closing <= 0: return
	a.w -= n*(1.72*closing)
	if closing < 95 or t.flash>0 or t.guard>0 or a.guard>0: return
	var damage = ball_damage(closing)
	# Only ball hits push a core.
	var push := minf(MAX_KNOCKBACK, 100.0 + 0.85*closing)
	t.knockback = (t.knockback + n*push).limit_length(MAX_KNOCKBACK)
	t.flash = 0.27
	apply_damage(a,t,damage,t.p-n*18)

func ball_damage(speed: float) -> int:
	return clampi(roundi((speed-70)*0.071),2,55)

func graze(a: Unit,t: Unit):
	if a.recalling or a==t or a.dead>0 or t.dead>0 or a.guard>0 or t.guard>0 or t.flash>0: return
	if a.curve_dt<=0 or elapsed<t.graze_ready.get(a.id,0.0) or not a.graze_bounds.has_point(t.p): return
	var sweep := rope_hit(a,t.p)
	if sweep.is_empty(): return
	t.graze_ready[a.id] = elapsed+GRAZE_COOLDOWN
	apply_damage(a,t,sweep[0],sweep[1])

func rope_hit(a: Unit,center: Vector2,gem: XPBlock=null) -> Array:
	var fastest := 0.0
	var hit_point := Vector2.ZERO
	for i in range(1,a.curve.size()):
		var start := a.curve[i-1]
		var span := a.curve[i]-start
		var len_sq := span.length_squared()
		if len_sq<0.0001: continue
		var f := clampf((center-start).dot(span)/len_sq,0.0,1.0)
		if gem!=null:
			# Clip to the six crystal faces in local space, including rope width.
			var origin := (start-center).rotated(-gem.angle)
			var ray := span.rotated(-gem.angle)
			var lo := 0.0
			var hi := 1.0
			for j in GEM.size():
				var normal: Vector2 = (GEM[j]-GEM[j-1]).orthogonal().normalized()
				var gap := normal.dot(GEM[j]-origin)+ROPE_WIDTH*0.5
				var speed_along := normal.dot(ray)
				if absf(speed_along)<0.00001:
					if gap<0: hi = -1.0
				elif speed_along>0: hi = minf(hi,gap/speed_along)
				else: lo = maxf(lo,gap/speed_along)
				if lo>hi: break
			if lo>hi: continue
			f = clampf(f,lo,hi)
		var point := start+span*f
		if gem==null and point.distance_squared_to(center)>GRAZE_RADIUS*GRAZE_RADIUS: continue
		# Track the same material point in world space. Only the sideways
		# sweep counts, independent of target movement or rope stretching.
		var prior := a.last_curve[i-1].lerp(a.last_curve[i],f)
		var speed := absf(span.cross(point-prior))/(sqrt(len_sq)*a.curve_dt)
		if speed>fastest:
			fastest = speed
			hit_point = point
	if fastest<GRAZE_MIN_SPEED: return []
	var damage := mini(GRAZE_MAX_DAMAGE,1+floori((fastest-GRAZE_MIN_SPEED)/GRAZE_SPEED_STEP))
	return [damage,hit_point]

func apply_damage(a: Unit,t: Unit,damage: int,point: Vector2):
	t.hurt_at = elapsed
	t.hp = maxi(0,t.hp-damage)
	hits.append([point,damage,0.54])
	if t.hp == 0:
		if a!=null: a.kills += 1
		t.dead = 2.0
		if t.id == 0: deaths += 1

func hit_block(a: Unit,block: XPBlock,damage: int,point: Vector2):
	if block.hp<=0: return
	block.hp = maxi(0,block.hp-damage)
	block.flash_until = elapsed+0.10
	hits.append([point,damage,0.54])
	if block.hp==0:
		block.respawn_at = elapsed+BLOCK_RESPAWN
		a.xp += BLOCK_XP
		pickups.append([block.p,elapsed,a.id,BLOCK_XP])

func block_sweep(a: Unit,block: XPBlock):
	if a.recalling or a.dead>0 or a.guard>0 or block.hp<=0 or a.curve_dt<=0: return
	if elapsed<block.rope_ready.get(a.id,0.0): return
	if not a.graze_bounds.grow(GEM_RADIUS).has_point(block.p): return
	var sweep := rope_hit(a,block.p,block)
	if sweep.is_empty(): return
	block.rope_ready[a.id] = elapsed+GRAZE_COOLDOWN
	hit_block(a,block,sweep[0],sweep[1])

# Use the same outline for drawing, ball deflection and body contact.
func block_push(delta: Vector2,radius: float,angle: float) -> Vector2:
	if delta.length_squared()>(GEM_RADIUS+radius)*(GEM_RADIUS+radius): return Vector2.ZERO
	var local := delta.rotated(-angle)
	var nearest := INF
	var inside := true
	var offset := Vector2.ZERO
	var outward := Vector2.ZERO
	for i in GEM.size():
		var edge: Vector2 = GEM[i]-GEM[i-1]
		var normal := edge.orthogonal().normalized()
		if normal.dot(local-GEM[i])>0: inside = false
		var diff := local-Geometry2D.get_closest_point_to_segment(local,GEM[i-1],GEM[i])
		if diff.length_squared()<nearest:
			nearest = diff.length_squared()
			outward = normal
			offset = diff
	if inside: return (outward*(radius+0.001)-offset).rotated(angle)
	if nearest>radius*radius: return Vector2.ZERO
	return offset.normalized().rotated(angle)*(radius+0.001-sqrt(nearest))

func block_contact(a: Unit,block: XPBlock):
	if a.dead>0 or block.hp<=0: return
	# Cores treat blocks as damage zones. Only balls bounce off their faces.
	if a.guard<=0 and elapsed>=block.body_ready.get(a.id,0.0):
		var normal := block_push(a.p-block.p,21.0,block.angle).normalized()
		if normal!=Vector2.ZERO:
			var closing := -a.v.dot(normal)
			block.body_ready[a.id] = elapsed+0.55
			if closing>=60:
				hit_block(a,block,clampi(roundi(closing*0.035),2,16),a.p-normal*21)
			apply_damage(null,a,BLOCK_CONTACT_DAMAGE,a.p+normal*12)
	if a.dead>0 or block.hp<=0 or a.recalling: return
	var ball_fix := block_push(a.b-block.p,BALL_RADIUS,block.angle)
	if ball_fix==Vector2.ZERO: return
	var n := ball_fix.normalized()
	var impact := -a.w.dot(n)
	a.b += ball_fix
	if impact<=0: return
	a.w += n*impact*1.72
	if impact<95 or a.guard>0 or elapsed<block.ball_ready.get(a.id,0.0): return
	block.ball_ready[a.id] = elapsed+0.14
	hit_block(a,block,ball_damage(impact),a.b-n*BALL_RADIUS)

func contact(a,t):
	if not a.recalling and not t.recalling and a.b.distance_squared_to(t.b)<BALL_DIAMETER*BALL_DIAMETER:
		var n = a.b.direction_to(t.b)
		var fix = n*(BALL_DIAMETER-a.b.distance_to(t.b))*0.5
		a.b -= fix
		t.b += fix
		var j = maxf(0,(a.w-t.w).dot(n))*0.92
		a.w -= j*n
		t.w += j*n
	strike(a,t)
	if t.dead<=0: strike(t,a)

func ball_position_clear(a: Unit,pos: Vector2) -> bool:
	var margin := Vector2.ONE*BALL_RADIUS
	if pos!=pos.clamp(FIELD.position+margin,FIELD.end-margin): return false
	for block in blocks:
		if block.hp>0 and block_push(pos-block.p,BALL_RADIUS,block.angle)!=Vector2.ZERO: return false
	for other in units:
		if other==a or other.dead>0: continue
		if pos.distance_to(other.p)<CORE_CONTACT: return false
		if not other.recalling and pos.distance_to(other.b)<BALL_DIAMETER: return false
	return true

func check_recall(a: Unit):
	if a.recalling or a.p.distance_squared_to(a.b)<MAX_LENGTH*MAX_LENGTH: return
	a.recalling = true
	a.recall_age = 0.0
	a.recall_axis = a.p.direction_to(a.b)
	a.w = Vector2.ZERO

func return_offset(a: Unit) -> Vector2:
	# Prefer the original side. Sweep both ways if the core has turned into
	# a corner. Stay intangible if no safe landing point exists yet.
	for radius in [RETURN_DISTANCE,56.0,108.0]:
		for i in 24:
			var angle := ceilf(i*0.5)*(1 if i%2 else -1)*TAU/24
			var offset: Vector2 = a.recall_axis.rotated(angle)*radius
			if ball_position_clear(a,a.p+offset): return offset
	return Vector2.ZERO

func update_recall(a: Unit,dt: float):
	a.recall_age += dt
	var progress := smoothstep(0.0,RECALL_TIME,a.recall_age)
	var goal := return_offset(a)
	var safe := goal!=Vector2.ZERO
	if not safe: goal = a.recall_axis*RETURN_DISTANCE
	var angle := a.recall_axis.angle_to(goal)
	var dir := a.recall_axis.rotated(angle*progress)
	a.b = a.p+dir*lerpf(MAX_LENGTH,goal.length(),progress)
	a.solve_rope(dt)
	if a.recall_age>=RECALL_TIME and safe:
		a.recalling = false
		# Never treat the recall displacement as a strike or a rope sweep.
		a.previous = a.rope.duplicate()
		a.curve_dt = 0.0

func step(dt,axis):
	elapsed += dt
	for a in units:
		if a.dead>0:
			a.dead -= dt
			if a.dead<=0:
				var best = -1.0
				var pos = CENTER
				for spot in SPAWNS:
					var gap = INF
					for t in units:
						if t!=a and t.dead<=0: gap = minf(gap,spot.distance_to(t.p))
					if gap>best:
						best = gap
						pos = spot
				a.spawn(pos)
				a.guard = 1.4
		else:
			move_unit(a,axis if a.id==0 else bot(a),dt)
			check_recall(a)
	for a in units:
		for t in units:
			if a.id<t.id and a.dead<=0 and t.dead<=0: contact(a,t)
	for block in blocks:
		if block.hp<=0 and elapsed>=block.respawn_at: place_block(block)
		if block.hp>0:
			for a in units: block_contact(a,block)
	for a in units:
		if a.dead<=0:
			check_recall(a)
			if a.recalling: update_recall(a,dt)
			else: a.solve_rope(dt)
	# Resolve ball hits first. Grazes never grant immunity to a following ball.
	for a in units:
		for t in units:
			graze(a,t)
		for block in blocks:
			block_sweep(a,block)
	collect_xp()
	for h in hits.duplicate():
		h[2] -= dt
		if h[2]<=0: hits.erase(h)

func _physics_process(dt):
	if paused: return
	var axis = control()
	if axis != Vector2.ZERO: active = true
	if active:
		for i in 3: step(dt/3,axis)
		top_speed = maxi(top_speed,roundi(units[0].w.length()))
	queue_redraw()

func txt(s,x,y,size,c=INK):
	draw_string(font,Vector2(x-600,y),s,HORIZONTAL_ALIGNMENT_CENTER,1200,size,c)

func caption(s,p: Vector2,size: int,c: Color=Color.WHITE):
	var at := p-Vector2(320,0)
	draw_string_outline(font,at,s,HORIZONTAL_ALIGNMENT_CENTER,640,size,4,Color(INK,c.a))
	draw_string(font,at,s,HORIZONTAL_ALIGNMENT_CENTER,640,size,c)

func meter(pos: Vector2,width: float,ratio: float):
	var left := pos-Vector2(width*0.5,0)
	draw_rect(Rect2(left-Vector2(1.5,1.5),Vector2(width+3,7)),INK)
	draw_rect(Rect2(left,Vector2(width*ratio,4)),Color("51df88"))

func crystal(p: Vector2,r: float,angle:=0.0,flash:=false):
	var points := PackedVector2Array()
	for vertex: Vector2 in GEM:
		points.append(p+vertex.rotated(angle)*(r/GEM_RADIUS))
	draw_colored_polygon(points,Color.WHITE if flash else XP_COLOR)
	if r>XP_RADIUS and not flash:
		var left := p+Vector2(-9,-14).rotated(angle)
		var right := p+Vector2(9,-14).rotated(angle)
		var down := Vector2(0,28).rotated(angle)
		draw_colored_polygon(PackedVector2Array([points[0],points[1],points[2],points[3],right+down,right]),Color("2aad81"))
		draw_colored_polygon(PackedVector2Array([points[0],points[5],points[4],points[3],left+down,left]),Color("92ecb9"))
		draw_colored_polygon(PackedVector2Array([points[0],points[5],left]),Color("cbffdf"))
		draw_colored_polygon(PackedVector2Array([points[3],points[2],right+down]),Color("208668"))
	points.append(points[0])
	draw_polyline(points,Color("20654c"),2.8 if r>XP_RADIUS else 1.4,true)

func draw_field():
	draw_rect(FIELD,Color("e3e6e8"))
	var grid := Color("cfd5d9")
	for x in range(40,1256,40):
		draw_line(Vector2(x,78),Vector2(x,710),grid,0.85,true)
	for y in range(80,711,40):
		draw_line(Vector2(24,y),Vector2(1256,y),grid,0.85,true)
	draw_rect(FIELD,Color("7e909c"),false,3)
	for i in crystals.size(): crystal(crystals[i],XP_RADIUS,crystal_angles[i])
	for block in blocks:
		if block.hp<=0: continue
		crystal(block.p,GEM_RADIUS,block.angle,elapsed<block.flash_until)
		if block.hp<BLOCK_HP:
			meter(block.p+Vector2(0,40),44,float(block.hp)/BLOCK_HP)

func draw_tether(a: Unit):
	if not a.recalling:
		draw_polyline(a.curve,INK,ROPE_WIDTH,true)
		return
	for j in range(0,a.curve.size()-1,4):
		draw_line(a.curve[j],a.curve[mini(j+2,a.curve.size()-1)],Color(INK,0.5),ROPE_WIDTH,true)

func draw_orb(a: Unit):
	var alpha := 1.0
	if a.recalling:
		alpha = 0.38+0.25*cos(a.recall_age*TAU*3.0/RECALL_TIME)
	var c: Color = COLORS[a.id]
	draw_circle(a.b,BALL_RADIUS,Color(c,alpha),true,-1,true)
	draw_circle(a.b,BALL_RADIUS,Color(INK,alpha),false,2.7,true)
	draw_circle(a.b,6.5,Color(INK,alpha),true,-1,true)

func draw_core(a: Unit):
	var c: Color = COLORS[a.id]
	if elapsed-a.hurt_at<0.09: c = Color.WHITE
	draw_circle(a.p,21,c,true,-1,true)
	draw_circle(a.p,21,INK,false,2.8,true)
	if a.guard>0: draw_circle(a.p,26,Color.WHITE,false,1.7,true)
	var below := a.p.y<FIELD.end.y-35
	meter(a.p+Vector2(0,28 if below else -32),40,a.hp/100.0)
	if a.id==0: caption("YOU",a.p+Vector2(0,-28 if below else -40),12)

func _draw():
	var user: Unit = units[0]
	draw_rect(Rect2(0,0,1280,760),Color("b7c0c6"))
	draw_set_transform(SCREEN_CENTER-user.p*CAMERA_ZOOM,0,Vector2.ONE*CAMERA_ZOOM)
	draw_field()
	for a in units:
		if a.dead<=0: draw_tether(a)
	for a in units:
		if a.dead<=0: draw_orb(a)
	for i in range(units.size()-1,-1,-1):
		if units[i].dead<=0: draw_core(units[i])
	for pickup in pickups:
		if pickup[2]!=0: continue
		var f: float = (elapsed-pickup[1])/0.48
		caption("+%d XP" % pickup[3],pickup[0]-Vector2(0,37+20*f),14,Color("a7ffaf",1-f*f))
	for h in hits:
		var f: float = 1.0-h[2]/0.54
		caption("−%d" % h[1],h[0]-Vector2(0,25+22*f),16,Color(Color.WHITE,1-f*f))

	draw_set_transform(Vector2.ZERO)
	var panel := Color("f9fafb")
	draw_rect(Rect2(0,0,1280,53),panel)
	draw_line(Vector2(0,53),Vector2(1280,53),Color("a8b4bc"),1)
	draw_circle(Vector2(31,27),7,COLORS[0],true,-1,true)
	txt("甩球竞技场",113,35,23)
	txt("自由练习" if solo else "本地乱斗  /  4 AI",268,33,16,MUTED)
	txt("生命  %d" % user.hp,437,34,18)
	crystal(Vector2(524,27),6)
	txt("经验  %d" % user.xp,585,34,18,Color("19714b"))
	txt("虚化回收" if user.recalling else "球速  %d" % roundi(user.w.length()),751,34,18)
	txt("最高  %d" % top_speed,896,33,16,MUTED)
	txt("击败  %d" % user.kills,1071,34,18)
	txt("阵亡  %d" % deaths,1202,34,18)
	draw_rect(Rect2(0,720,1280,40),panel)
	txt("WASD / 方向键  移动　　　 空格  暂停　　　 R  重开　　　 Tab  切换模式并重开　　　 F11  全屏",640,746,15,MUTED)
	if not active:
		caption("移动开始",Vector2(640,238),28)
		caption("拾取小晶体 +1 XP     ·     击碎大晶体 +%d XP" % BLOCK_XP,Vector2(640,564),19)
		caption("本体接触大晶体会损失 %d 点生命" % BLOCK_CONTACT_DAMAGE,Vector2(640,592),16)
	elif paused or user.dead>0:
		caption("已暂停   ·   空格继续" if paused else "%.1f 秒后重新入场" % user.dead,Vector2(640,390),25)

