(** Read a real cut link with the two actual physical tags and the tag
    of the original operand. At the root the active full wire is literal. *)
From Stdlib Require Import List Lia.
From ManuscriptShiftSchema Require Query.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftInduction Require Selected.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
From ManuscriptFullCutObserver Require Schema.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition vector d C s T dd D y A k full x xm r rm marks active n i:=
 nth i[d;C;s;T;dd;D;y;A;k;full;x;xm;r;rm;marks;active;n]Zero.

Theorem at_rows G e c p d C s T dd D y A k full x xm r rm marks active n
 (link:derives G(Selected.link ManuscriptFullCutObserver.Schema.K e c(tj d C s T)p(tj dd D y A)))
 (inc:le G(e 1)(e 5))
 (old:derives G(row(e 1)(e 2)Tree[c;tj d C s T]))
 (fresh:derives G(row(e 5)(e 6)Tree[p;tj dd D y A]))
 (old_tag:derives G(ManuscriptFullCutObserver.Schema.tag e true c x xm))(new_tag:derives G(ManuscriptFullCutObserver.Schema.tag e false p r rm))
 (donor:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (base:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(level:derives G(ManuscriptFullCutObserver.Schema.num e[d;Succ(Add n k)]))
 (lifted:derives G(ManuscriptFullCutObserver.Schema.raised e k full active))(fee:le G active(ManuscriptFullCutObserver.Schema.bound e)):
 derives G(ManuscriptFullCutObserver.Schema.cut e k active x r).
Proof.
 pose(known:=imp_elim _ _ _ link(TagPackets.typed_tj G d C s T)).
 eapply(ManuscriptFullCutObserver.Schema.get G e _ _ _ _ (vector d C s T dd D y A k full x xm r rm marks active n)known).
 - destruct(Query.labels _ _ _ _ _ _ _ _ old)as [[[od oc]os]ot].
   destruct(Query.labels _ _ _ _ _ _ _ _ fresh)as [[[nd nc]ns]nt].
   pose(Q:=Space.numeric G(e 1)(e 5)). pose(W:=transitive _ _ _ _ inc Q).
   pose(B:=Space.original G(e 1)(e 5)). pose(N:=Space.target G(e 1)(e 5)).
   pose(kn:=transitive G k _ _ (ArithmeticDigitBounds.extend_left G n k)
     (ArithmeticCallBounds.forget_successor _ _ _(Payment.within _ _ _ _ _ 1 level))).
   intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]] idx;try lia;unfold vector;cbn[nth].
   all:first[exact fee|solve[eapply transitive;[eassumption|exact W]]|solve[eapply transitive;[eassumption|exact Q]]|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 donor)B)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 donor)B)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 old_tag)B)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 old_tag)B)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 new_tag)N)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 new_tag)N)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 base)W)].
 - repeat first[exact old_tag|exact new_tag|exact donor|exact base|exact level|exact lifted|apply eq_reflexivity|apply and_intro].
Qed.

Theorem root G e c p y n full marks x xm r rm
 (link:derives G(Selected.link ManuscriptFullCutObserver.Schema.K e c(CutCodomain.old e)p(CutCodomain.dest e y)))
 (inc:le G(e 1)(e 5))
 (old:derives G(row(e 1)(e 2)Tree[c;CutCodomain.old e]))
 (fresh:derives G(row(e 5)(e 6)Tree[p;CutCodomain.dest e y]))
 (old_tag:derives G(ManuscriptFullCutObserver.Schema.tag e true c x xm))(new_tag:derives G(ManuscriptFullCutObserver.Schema.tag e false p r rm))
 (donor:derives G(ManuscriptFullCutObserver.Schema.tag e true(e 9)full marks))
 (base:derives G(ManuscriptFullCutObserver.Schema.num e[e 12;n]))(succ:derives G(ManuscriptFullCutObserver.Schema.num e[e 15;Succ n])):
 derives G(ManuscriptFullCutObserver.Schema.cut e Zero full x r).
Proof.
 eapply(at_rows G e c p _ _ _ _ _ _ _ _ Zero full x xm r rm marks full n
  link inc old fresh old_tag new_tag donor base).
 - eapply two_equal;[apply eq_reflexivity| |exact succ].
   apply ArithmeticEquality.successor,ArithmeticEquality.symmetry,arithmetic,addition_zero.
 - apply or_left;apply and_intro;apply eq_reflexivity.
 - exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 donor)(Space.original _ _ _)).
Qed.
Print Assumptions at_rows.
Print Assumptions root.
