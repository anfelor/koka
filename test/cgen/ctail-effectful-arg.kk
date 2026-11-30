// The recursive argument can yield while the result list is being built.
fun keep(xs : list<int>, next : list<int> -> <div|e> list<int>) : <div|e> list<int>
  match xs
    Cons(x,xx) -> Cons(x, keep(next(xx), next))
    Nil -> Nil

fun main()
  keep([1,2,3], id).show.println
