package ptsrk.pointfree.typechecker

import collections.immutable.Default.*
import ptsrk.pointfree.typechecker.Part.*
import ptsrk.pointfree.typechecker.Term.*
import kotlin.test.*

data Binder { Lambda `lam`, Pi `Π` }

data NormalTerm {
  Sort(rank : Nat) `𝒰 rank`
  Bind(kind : Binder, domain : NormalTerm, body : NormalTerm) {
    override fun toString() = "(${kind} ${domain} ${body})"
  }
  Head(index : Nat, arguments : List<NormalTerm> = listOf()) {
    override fun toString() : String {
      val slot = (0..<index).fold("fzero") { i, _ -> "(fsucc ${i})" }
      val head = "(var ${slot})"
      return arguments.fold(head) { f, x -> "(app ${f} ${x})" }
    }
  }
}

data Term {
  Neutral(level : Nat, arguments : List<Term> = listOf()) {
    override fun toString() = eval(scope()).toString()
  }
  Spine(rule : Rule, ranks : List<Nat>, args : List<Term> = listOf(), at : Nat = Nat.ZERO) {
    override fun toString() = eval(scope()).toString()
    val kind   get() = if (at < rule.lambdas) Binder.Lambda else Binder.Pi
    val domain get() = part(rule.domains[at])
    fun advance(x : Term) = Spine(rule, ranks, args + x, at + 1).reduce()
    fun reduce() : Term   = if (at == rule.domains.size) part(rule.tail) else this
    fun pi(vararg domains : Part, tail : Part) =
      Spine(Rule(listOf(*domains), Nat.ZERO, tail), ranks, args)
  }
  Sort(rank : Nat) `𝒰 rank`
}

operator fun Term.invoke(x : Term) : Term = when (this) {
  is Neutral -> Neutral(level, arguments + x)
  is Spine -> {
    require(kind == Binder.Lambda) { "A product type cannot be applied" }
    advance(x)
  }
  is Sort -> error("A universe cannot be applied")
}

fun Term.scope(depth : Nat = Nat.ZERO) : Nat = when (this) {
  is Neutral -> arguments.fold(maxOf(depth, level + 1)) { d, x -> x.scope(d) }
  is Spine   -> args.fold(depth) { d, x -> x.scope(d) }
  is Sort    -> depth
}

fun Term.eval(depth : Nat = Nat.ZERO) : NormalTerm = when (this) {
  is Neutral -> NormalTerm.Head(depth - (level + 1), arguments.map { it.eval(depth) })
  is Spine   -> NormalTerm.Bind(kind, domain.eval(depth),
                               advance(Neutral(depth)).eval(depth + 1))
  is Sort    -> NormalTerm.Sort(rank)
}

fun Term.convertibleTo(term : Term, depth : Nat = Nat.ZERO) = (eval(depth) == term.eval(depth))

fun Term.inferTy(context : List<Term> = listOf()) : Term? = when (this) {
  is Neutral -> {
    val head = context.getOrNull(level) ?: error("Unbound variable")
    arguments.fold(head) { f, x ->
      require(f is Spine && f.kind == Binder.Pi &&
              x.checkTy(f.domain, context)) { "Ill-typed application" }
      f.advance(x)
    }
  }
  is Spine -> if (kind == Binder.Lambda) null else {
    val a = domain.inferTy(context) as? Sort ?: error("Expected a type in a universe")
    val b = advance(Neutral(context.size)).inferTy(context + domain) as? Sort
     ?: error("Expected a type in a universe")
    Sort(maxOf(a.rank + 1, b.rank))
  }
  is Sort -> Sort(Nat.ZERO)
}

fun Term.checkTy(expected : Term, context : List<Term> = listOf()) : Boolean {
  val depth = context.size
  if (this is Spine && kind == Binder.Lambda) {
    if (expected !is Spine || expected.kind != Binder.Pi) return false
    val x = Neutral(depth)
    return domain.convertibleTo(expected.domain, depth) &&
     advance(x).checkTy(expected.advance(x), context + domain)
  }
  return inferTy(context)?.convertibleTo(expected, depth) ?: false
}

data Judgement(term : Term, type : Term) {
  init {
    require(type.inferTy() is Sort) { "Type of an expression must be a type" }
    require(term.checkTy(type)) { "Subject does not have the declared type" }
  }
  infix fun hasType(candidate : Judgement) = type.convertibleTo(candidate.term)
  operator fun invoke(argument : Judgement) : Judgement {
    require(type is Spine && type.kind == Binder.Pi) { "Expected a function" }
    require(type.domain.convertibleTo(argument.type)) { "Argument type mismatch" }
    return Judgement(term(argument.term), type.advance(argument.term))
  }
}

data Part {
  Ua, Ub, Uc, LastUniverse, A, B, Bx, Cxy, ITerm, KTerm, STerm, SType,
  Family, Motive, Branch, Section
}

data Rule(domains : List<Part>, lambdas : Nat, tail : Part)

fun Spine.part(p : Part) : Term = when (p) {
  Ua -> Sort(ranks[0])
  Ub -> Sort(ranks[1])
  Uc -> Sort(ranks[2])
  LastUniverse -> Sort(ranks.last())
  A     -> args[0]
  B     -> args[1]
  Bx    -> args[1](args.last())
  Cxy   -> args[2](args[3])(args[4])
  ITerm -> args.last()
  KTerm -> args[2]
  STerm, SType -> {
    val x = args.last()
    val head = if (p == STerm) args[3] else args[2]
    head(x)(args[4](x))
  }
  Family  -> pi(A, tail = Ub)
  Motive  -> pi(A, Bx, tail = Uc)
  Branch  -> pi(A, Bx, tail = Cxy)
  Section -> pi(A, tail = Bx)
}

fun Term.bodyRank(context : List<Term> = listOf()) : Nat {
  if (this is Spine && kind == Binder.Lambda) {
    return advance(Neutral(context.size)).bodyRank(context + domain)
  }
  val sort = inferTy(context) as? Sort ?: error("Expected a type in a universe")
  return sort.rank
}

val Rule.fields get() = domains.count { it in listOf(Ua, Ub, Family, Motive) } +
  if (tail == LastUniverse) 1 else 0

fun Rule.instantiate(ranks : List<Nat>) : Judgement {
  require(ranks.size == fields) { "Wrong number of rank parameters" }
  val term = Spine(this, ranks).reduce()
  val (typeTail, typeRanks) = when (tail) {
    ITerm, KTerm -> A to ranks
    STerm -> SType to ranks
    else  -> LastUniverse to (ranks + term.bodyRank())
  }
  val type = Rule(domains.subList(0, lambdas), Nat.ZERO, typeTail)
  return Judgement(term, Spine(type, typeRanks).reduce())
}

data Telescope(domains : List<Part>, body : Part, shortest : Nat) {
  P(listOf(Ua, Family, A), Bx, Nat(2)),
  I(listOf(Ua, A), ITerm, Nat(2)),
  K(listOf(Ua, Ub, A, B), KTerm, Nat(3)),
  S(listOf(Ua, Family, Motive, Branch, Section, A), STerm, Nat(3))
}

fun Telescope.implementation(cut : Nat) : Rule {
  val first = if (this == Telescope.P) 2 else domains.size
  require(cut >= first && cut <= domains.size) { "Invalid body boundary" }
  return Rule(domains, cut, body)
}

fun Telescope.result(cut : Nat) : Rule {
  require(this != Telescope.P && cut > Nat.ZERO && cut <= domains.size) { "Invalid result boundary" }
  return Rule(domains, cut, if (this == Telescope.S) SType else A)
}

fun Telescope.universe(length : Nat, cut : Nat) : Rule {
  require(length >= shortest && length <= domains.size) { "Invalid telescope prefix" }
  require(cut > Nat.ZERO && cut <= length) { "Invalid universe boundary" }
  return Rule(domains.subList(0, length), cut, LastUniverse)
}

fun scheme(tag : Int) : Rule {
  require(tag in 2..255) { "Expected a scheme byte" }
  val t = Telescope.entries[tag ushr 6]
  val cut = Nat(tag and 7)
  return when (val prefix = (tag ushr 3) and 7) {
    0 -> t.implementation(cut)
    7 -> t.result(cut)
    else -> t.universe(Nat(prefix), cut)
  }
}

fun u(rank : Nat) = Judgement(Sort(rank), Sort(Nat.ZERO))

fun verify(byte : ()-> Int) : Judgement {
  fun rank() : Nat {
    fun octet() : Int {
      val b = byte()
      require(b in 0..255) { "Incomplete Nat" }
      return b
    }
    val first = octet()
    if (first < 128) return Nat(first)
    var n = (first and 127).toLong()
    var end = 2
    var pos = 1
    var previousBits = 7
    var bits = 7
    while (true) {
      val b = octet()
      pos += 1
      val boundary = (pos == end)
      val width = if (boundary) 7 else 8
      if (n > (Long.MAX_VALUE ushr width)) throw ArithmeticException("Nat overflow")
      n = (n shl width) or (if (boundary) b and 127 else b).toLong()
      bits += width
      if (boundary) {
        if (b < 128) {
          require(n ushr previousBits > 0) { "Nonminimal Nat" }
          return n.toNat()
        }
        if (end == 16) throw ArithmeticException("Nat overflow")
        previousBits = bits
        end += end
      }
    }
  }
  val stack = ArrayDeque<Judgement>()
  while (true) {
    when (val tag = byte()) {
      -1 -> {
        require(stack.size == 1) { "Expected one complete certificate" }
        return stack.last()
      }
      0 -> {
        require(stack.size >= 2) { "Missing operand" }
        val x = stack.removeLast()
        stack.addLast(stack.removeLast()(x))
      }
      1 -> stack.addLast(u(rank()))
      else -> {
        val rule = scheme(tag)
        stack.addLast(rule.instantiate((1..rule.fields).map { rank() }))
      }
    }
  }
}

internal class TypecheckerTest {
  @kotlin.test.Test fun identityAndItsType() {
    val zero = u(Nat.ZERO)
    val id = Telescope.I.implementation(Nat(2)).instantiate(listOf(Nat.ZERO))
    val family = Telescope.I.result(Nat(1)).instantiate(listOf(Nat.ZERO))
    val p = Telescope.P.implementation(Nat(2)).instantiate(listOf(Nat.ZERO, Nat(1)))
    val idType = p(zero)(family)
    assertTrue(id hasType idType)
    assertEquals(u(Nat(7)).term.eval(), id(zero)(u(Nat(7))).term.eval())
    assertFailsWith<IllegalArgumentException> { idType(zero) }
  }
  @kotlin.test.Test fun rocqSyntax() {
    val x = Neutral(Nat.ZERO)
    val applied = Neutral(Nat(1), listOf(x, u(Nat(7)).term))
    val application = "(app (app (var fzero) (var (fsucc fzero))) 𝒰 7)"
    assertEquals(application, applied.toString())
    val id = Telescope.I.implementation(Nat(2)).instantiate(listOf(Nat.ZERO))
    val subject = "(lam 𝒰 0 (lam (var fzero) (var fzero)))"
    val classifier = "(Π 𝒰 0 (Π (var fzero) (var (fsucc fzero))))"
    assertEquals(subject, id.term.toString())
    assertEquals(classifier, id.type.toString())
  }
  @kotlin.test.Test fun readerBoundaries() {
    fun read(vararg bytes : Int) : Judgement {
      val input = bytes.iterator()
      return verify { if (input.hasNext()) input.nextInt() else -1 }
    }
    assertEquals(u(Nat(7)).term.eval(), read(66, 0, 1, 0, 0, 1, 7, 0).term.eval())
    assertFailsWith<ArithmeticException> { read(1, *IntArray(16) { 255 }) }
    assertFailsWith<IllegalArgumentException> { read(1, 128, 0) }
    assertFailsWith<IllegalArgumentException> { read(16) }
    assertFailsWith<IllegalArgumentException> { read(1, 255) }
    assertFailsWith<IllegalArgumentException> { read(0) }
  }
}

internal class CatalogueTest {
  @kotlin.test.Test fun allShapes() {
    val seeds = listOf(Telescope.P.implementation(Nat(2)), Telescope.I.implementation(Nat(2)),
                       Telescope.K.implementation(Nat(4)), Telescope.S.implementation(Nat(6)))
    val pending = ArrayDeque(seeds)
    val seen = mutableSetOf<Rule>()
    while (pending.isNotEmpty()) {
      val r = pending.removeFirst()
      if (!seen.add(r)) continue
      if (r.lambdas < r.domains.size) {
        pending.addLast(Rule(r.domains, r.lambdas + 1, r.tail))
      }
      if (r.lambdas > 0) {
        val end = when (r.tail) {
          ITerm, KTerm -> A
          STerm -> SType
          else -> LastUniverse
        }
        pending.addLast(Rule(r.domains.subList(0, r.lambdas), Nat.ZERO, end))
      }
    }
    val required = seen.filter { r -> r.lambdas > 0 && (r.tail != LastUniverse ||
      (r.domains.size >= 2 && r.domains != listOf(Ua, Ub))) }.toSet()
    val actual = (2..255).mapNotNull { runCatching { scheme(it) }.getOrNull() }
    assertEquals(66, seen.size)
    assertEquals(49, actual.size)
    assertEquals(required, actual.toSet())
  }
}
