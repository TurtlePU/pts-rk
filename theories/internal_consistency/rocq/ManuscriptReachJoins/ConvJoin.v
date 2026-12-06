(** Conversion at a reachable deletion input. Only the typed field is a call
    to the guarded induction. Renew computes the signed field separately. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services Rules.
From ManuscriptDeletionWalk Require Walk.
From ManuscriptDeletionConversion Require Assemble Case Hidden Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionReach Require Driver Request.
From ManuscriptReachJoins Require Same.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation act f:=(mapped(rename_term f)).

Lemma previous_ren G J f R p a (m:moves G J f)(I:derives G(Request.goal R p(Assemble.child a))):
 derives J(Request.goal R(act f p)(Assemble.child(act f a))).
Proof.
 pose proof(m _ I)as h;rewrite Request.goal_ren in h.
 eapply(eq_rect _ (derives J)h _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;reflexivity.
Qed.

Lemma at_classifier G R (same:Same.step R) p a w C z (D:Case.packet G p a w)
 (site:Case.entry G p a w C z)(guard:derives G(Request.test R p(coords conversion a)w))
 (I:derives G(Request.goal R p(Assemble.child a))):derives G(Case.output p a w).
Proof.
 apply(Case.from_answer _ _ _ _ _ _ D site).
 destruct site as [[[[[[[fund hidden] small] op] fee] size] payl] payr].
 destruct(Case.prepare _ _ _ _ _ D hidden small)as [request0 fit].
 destruct D as [[[env parent] kids] visible].
 apply(Same.field G R same p(coords conversion a)w(Assemble.child a)(Assemble.args w C)
   CConversion[a 3;a 4;a 5;a 6]2 env(and_right _ _ _ parent)eq_refl eq_refl).
 - intros i hi;destruct i as [|[|[|[|i]]]];try lia;reflexivity.
 - intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;reflexivity.
 - exact guard.
 - exact I.
 - exact request0.
 - apply eq_reflexivity.
 - exact fit.
Qed.

Theorem deduct R C (same:Same.step R)(live:Same.live R C conversion):
 Driver.branch R(Walk.setup(Six.setup C))conversion.
Proof.
 intros G p a w svc six head reg kids raw IH fit guard P.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p(Six.setup C))))in svc.
 pose proof(and_left _ _ _ svc)as E;rewrite fixed_sub in E.
 destruct(Six.resources _ _ _ (and_right _ _ _ svc))as [[ready widths] extra].
 pose(D:=(E,P,kids,fit):Case.packet G p a w).
 pose(child:=IH 0 _ eq_refl).
 change(derives G(Case.output p a w)).
 eapply(live G p a w _ extra ready widths E guard P);intros J f m z active;rewrite Case.out_ren.
 pose(D1:=Case.move _ _ _ _ _ _ m D).
 pose proof(m _ ready)as installed;rewrite Bank.ready_ren in installed.
 pose(paid:=Bank.charge _ _ _ _ _ installed D1 active).
 pose(first:=Same.move_guard _ _ _ _ conversion _ _ _ ltac:(cbn;auto 8)m guard).
 pose(prev:=previous_ren _ _ _ _ _ _ m child).
 eapply(Hidden.compute J _ _ _ z _ D1 paid);intros K g l A site;rewrite Case.out_ren.
 exact(at_classifier _ _ same _ _ _ _ _ (Case.move _ _ _ _ _ _ l D1)site
  (Same.move_guard _ _ _ _ conversion _ _ _ ltac:(cbn;auto 8)l first)
  (previous_ren _ _ _ _ _ _ l prev)).
Qed.
Print Assumptions at_classifier.
Print Assumptions deduct.
