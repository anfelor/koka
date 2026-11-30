// The rows after a failing guard become a fallback that is only reached from
// `Cons`: on its own it has no `Nil` branch, but its match must still have one.
type lex
  Key(s : string)
  Id(s : string)

struct range( start : int )
value struct lexeme( r : range, lex : lex )

fun check(xs : list<lexeme>) : int
  match xs
    Nil -> 0
    Cons(Lexeme(_, Key(k)), Cons(Lexeme(_, Id), rest)) | k == "fun" -> check(rest)
    Cons(Lexeme(n, _), rest) -> n.start + check(rest)

fun main()
  println(check([Lexeme(Range(1), Key("fun")), Lexeme(Range(2), Id("a")), Lexeme(Range(3), Id("b"))]))
