// A unit result that is live across an effectful call is captured by the continuation closure.
effect ask
  ctl ask(): int

fun step(x: int): ask ()
  if ask() > x then () else ()

fun go(xs: list<int>): ask list<()>
  xs.map fn(x)
    val u = step(x)
    val y = ask()
    if y > 100 then u else u

pub fun main()
  with ctl ask() resume(10)
  println(go([1,2,3]).length)
