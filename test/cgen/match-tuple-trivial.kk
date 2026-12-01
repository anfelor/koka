fun pick(a : maybe<string>, b : maybe<string>) : string
  match (a,b)
    (Nothing,Nothing) -> "none"
    _ -> a.default("b")

fun main()
  println(pick(Nothing,Nothing) ++ pick(Nothing,Just("x")) ++ pick(Just("a"),Nothing))
