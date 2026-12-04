// A struct consumed field by field and whole: SinkJoins must not move a join into a scope that already binds a path its body binds (`s1.deref`).
struct info( a : maybe<int>, b : maybe<string> )

fun merge( s1 : info, s2 : info ) : info
  fun pick(x : maybe<v>, y : maybe<v>) : maybe<v>
    match x
      Nothing -> y
      _ -> x
  Info(pick(s1.a, s2.a), pick(s1.b, s2.b))

pub fun main()
  val i = merge(Info(Nothing, Just("x")), Info(Just(1), Nothing))
  println(i.a.default(0).show ++ i.b.default("-"))
