// The continuation after the first check forwards the accumulator past another check.
noinline fun check(x : int) : exn int
  if x < 0 then throw("negative") else x

fun expand(xs : list<int>) : exn list<int>
  match xs
    Cons(x,xx) -> Cons(check(check(x)), expand(xx))
    Nil -> Nil

fun main()
  expand([1,2,3]).show.println
