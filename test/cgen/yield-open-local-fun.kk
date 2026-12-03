// At -O2, `many1(digit)` is inlined: its parameter becomes a local `val p = .open(fn…)`,
// whose call `p()` yields under the multi-shot `nondet` handler.
effect nondet
  ctl flip() : bool
  ctl fail() : a

fun select(xs)
  match xs
    Nil        -> fail()
    Cons(x,xx) -> if flip() then x else select(xx)

val solutions = handler
  return(x)  [x]
  ctl fail() []
  ctl flip() resume(True) ++ resume(False)

effect fun symbol(s : string) : string

fun parse(input : string, action : () -> <nondet,symbol|e> a) : <nondet|e> a
  var cs := input
  handle action
    return(x)
      if cs.is-empty then x else fail()
    fun symbol(s)
      match cs.starts-with(s)
        Nothing    -> fail()
        Just(rest) -> { cs := rest.string; s }

val digits = list(0,9).map(show)

fun digit() : <nondet,symbol> string
  symbol(select(digits))

fun choice(p1,p2)
  if flip() then p1() else p2()

fun many(p : () -> <nondet,div|e> a) : <nondet,div|e> list<a>
  choice{ many1(p) }{ [] }

fun many1(p : () -> <nondet,div|e> a) : <nondet,div|e> list<a>
  Cons(p(),many(p))

fun number()
  val ds = many1(digit)
  ds.join

pub fun test()
  with solutions
  parse("2"){ number() }

pub fun main()
  test().show.println
