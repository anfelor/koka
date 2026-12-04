// Three mutually tail-recursive functions whose argument tuples are
// (list, bool), (list) and (list, list): one advertises 2 scanned words,
// another puts a raw bool in the second word. The worker's sum pads the
// (list, bool) alternative, so that its bool follows both scanned words.
fun f(x: list<int>, b: bool): div int
  match x
    Cons(_, xx) -> if b then g(xx) else h(xx, xx)
    Nil -> 0

fun g(y: list<int>): div int
  match y
    Cons(_, yy) -> f(yy, False)
    Nil -> 1

fun h(p: list<int>, q: list<int>): div int
  match p
    Cons(_, pp) -> f(pp, True)
    Nil -> q.length

pub fun main()
  println(f([1,2,3,4,5,6,7], True))
