// An operation with a type parameter that its signature does not use: Koka quantifies the
// clause in the handler over it, which the typed backend drops, while Core still applies it.
effect rep
  fun report<a>(x : int) : ()

pub fun main()
  with fun report(x) println(x)
  report(1)
  report(2)
