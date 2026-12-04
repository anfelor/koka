// A guard on a nested pattern: SinkJoins must not move a join into a scope that already binds a path its body binds (`lexs.deref`).
struct range( start : int )

type lex
  LexKeyword(s : string)
  LexId(s : string)

value struct lexeme( range : range, lex : lex )

fun check(lexs: list<lexeme>): int
  match lexs
    Nil -> 0
    Cons(Lexeme(_, LexKeyword(keyw)), Cons(Lexeme(_, LexId), rest)) | keyw == "fun" -> check(rest)
    Cons(Lexeme(rng, _), rest) -> rng.start + check(rest)

pub fun main()
  val r = Range(1)
  println(check([Lexeme(r, LexKeyword("fun")), Lexeme(r, LexId("a")), Lexeme(r, LexId("b"))]))
