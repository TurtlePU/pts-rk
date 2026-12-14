(** Interface at a physical typing child that keeps the operand and both
    telescopes. The child guard is tested after its two credits are chosen. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptDeletionWalk Require Import Child Invariant Services Rules.
From ManuscriptDeletionWalk Require Abstraction.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachCalls Require Call.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation act f := (mapped(rename_term f)).

Definition step R := forall G p (x w y v:env),
 (forall i,1<=i<=3 -> x i=y i) -> (forall i,1<=i<=9 -> w i=v i) ->
 derives G(Le(Succ(y 0))(x 0)) -> derives G(inputs p y v) ->
 derives G(Request.test R p x w) -> derives G(Request.test R p y v).

Definition live R C k := forall G p a w Z, derives G(subst_formula p C) ->
 derives G(Bank.ready p) -> derives G(Six.widths p) -> derives G(fixed p) ->
 derives G(Request.test R p(coords k a)w) -> derives G(inputs p(coords k a)w) ->
 (forall J f,moves G J f -> forall z,Bank.live J(act f p)(act f w)z ->
   derives J(rename_formula f Z)) -> derives G Z.

Lemma move_guard G J R p k a w f (kind:In k types)(m:moves G J f)
 (guard:derives G(Request.test R p(coords k a)w)):
 derives J(Request.test R(act f p)(coords k(act f a))(act f w)).
Proof.
 pose proof(m _ guard)as h;rewrite Request.test_ren in h.
 rewrite (Request.test_ext R _ _ _ _ _ _ (fun _=>eq_refl)
  (fun i _=>Abstraction.head_ren k a f i kind)(fun _ _=>eq_refl))in h;exact h.
Qed.

Theorem field G R (transfer:step R) p parent w x v tag xs slot
 (fixed0:derives G(fixed p))(fund:derives G(credit p parent w))
 (layout:parent 0=node tag xs)(hit:nth_error xs slot=Some(x 0))
 (ctx:forall i,1<=i<=3->parent i=x i)(keep:forall i,1<=i<=9->w i=v i)
 (guard:derives G(Request.test R p parent w))(IH:derives G(Request.goal R p x))
 (request0:derives G(request p x v))(z:derives G(Eq(v 0)Zero))
 (fit:forall i,i<14->i<>9->derives G(Le(v i)(p 25))):derives G(answer p x v).
Proof.
 assert(down:derives G(Le(Succ(x 0))(parent 0))).
 { rewrite layout. pose proof(child_code G tag xs slot ltac:(apply nth_error_Some;rewrite hit;discriminate))as d.
   rewrite (nth_error_nth xs slot Zero hit)in d;exact d. }
 eapply(Call.with_credit G p parent w x v tag xs slot fixed0 fund layout hit).
 - rewrite <-(keep 9 ltac:(lia));apply ArithmeticPairSquaring.lower.
 - intros J f m d h;cbv zeta;intros zero fit16 req.
   pose proof(m _ IH)as child;rewrite Request.goal_ren in child.
   pose proof(m _ guard)as before;rewrite Request.test_ren in before.
   apply(Request.invoke _ _ _ _ _ child zero fit16);[|exact req].
   apply(transfer J(act f p)(act f parent)(act f w)(act f x)(Child.priced(act f v)d h)).
   + intros i j;unfold mapped;rewrite ctx by exact j;reflexivity.
   + intros i j;unfold mapped;rewrite keep by exact j.
     destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;reflexivity.
   + exact(m _ down).
   + exact req.
   + exact before.
 - exact request0.
 - exact z.
 - exact fit.
Qed.
Print Assumptions field.
