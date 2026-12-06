(** The selected domain and donor are shared by every under-binder premise. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBinders Require Shape Source Guards Collect Target Children.
From ManuscriptFundedStructural Require Rank Stage.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutPlan CutAppDescent CutSpine.
From ManuscriptFundedImages Require Lift.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Record header G mode (e w:env) m t dm l A:Type:=Header{
 number_paid:derives G(Le dm(e 7)); number_row:derives G(fact(e 6)(Succ(e 5))Natural[dm;Succ m]);
 donor_paid:derives G(Le l(e 7)); donor_row:derives G(Lift.row mode e w l);
 domain_row:derives G(Collect.point mode e w m t A)
}.
Local Set Implicit Arguments.
Arguments number_paid {_ _ _ _ _ _ _ _ _} _.
Arguments number_row {_ _ _ _ _ _ _ _ _} _.
Arguments donor_paid {_ _ _ _ _ _ _ _ _} _.
Arguments donor_row {_ _ _ _ _ _ _ _ _} _.
Arguments domain_row {_ _ _ _ _ _ _ _ _} _.
Unset Implicit Arguments.
Lemma lift_ren mode e w l f:rename_formula f(Lift.row mode e w l)=Lift.row mode(act f e)(act f w)(rn f l).
Proof. destruct mode;unfold Lift.row;[rewrite fact_rename|];reflexivity. Qed.
Lemma move G J f mode e w m t dm l A (v:mv G J f)(chosen:header G mode e w m t dm l A):
 header J mode(act f e)(act f w)(rn f m)(rn f t)(rn f dm)(rn f l)(rn f A).
Proof. constructor.
 - exact(v _ (number_paid chosen)).
 - pose proof(v _ (number_row chosen))as p;rewrite fact_rename in p;exact p.
 - exact(v _ (donor_paid chosen)).
 - rewrite <-lift_ren;exact(v _ (donor_row chosen)).
 - rewrite <-Collect.point_ren;exact(v _ (domain_row chosen)).
Qed.
Section Binder.
Context {G k mode e v s a ps n g tape w m} (D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m).
Context {dm l A}(H:header G mode e w m(a 4)dm l A).
Definition inner:=Source.inner D dm l A(number_row H)(number_paid H)(donor_row H)(donor_paid H)
 (and_left _ _ _(and_right _ _ _(domain_row H)))(and_right _ _ _(and_right _ _ _(domain_row H))).
End Binder.
Theorem run G k mode e v s a ps n g tape w m dm l h im
 (b:=CutAppDescent.below w(a 3)dm l(a 4)(im 4))
 (D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m)
 (H:header G mode e w m(a 4)dm l(im 4))(pred:derives G(Eq(Succ h)s))
 (picked:forall i,4<=i<=Shape.last_term k->derives G(Collect.point mode e(Children.wire k i w b)(Guards.depth k i m)(a i)(im i))):
 CutPlan.plan G Frame.rel mode e v s(Shape.rule k)a ps.
Proof.
 pose(images:=fun i hi=>and_left _ _ _(and_right _ _ _(picked i hi))).
 pose(fit:=Guards.small G k a w im m dm _ _ _ (Stage.guard D)(Stage.wb D)(Stage.tip_bound D 2 ltac:(lia))
 (Stage.tip_bound D 3 ltac:(lia))(Source.m_paid D)(number_paid H)(fun i hi=>and_left _ _ _(picked i hi))).
 pose(rows:=Guards.install G k a w im m dm _ _ _ _ (Stage.guard D)(Stage.copy D)(Stage.num D)(Stage.context_row D)
 (number_row H)(fun i hi=>and_right _ _ _(and_right _ _ _(picked i hi)))).
 eapply(CutPlan.Replay _ _ _ _ _ _ _ _ _ _ h pred
 (Target.label _ k mode e w a im m dm l _ (Stage.old D)(Stage.dest D)(Source.table D)(Source.cut_index D)
 (Stage.guard D)(Source.view D)(donor_row H)images)fit rows).
 - destruct k;apply eq_reflexivity.
 - pose(grades:=Guards.grades _ k _ _ _ (Stage.guard D)).
   pose(I:=inner D H).
   eapply(Children.issue G k mode e v s w a im ps tape m dm l(Stage.ready D)(Stage.setup D)
    (Stage.same D)(Stage.less D)(Source.outer D)I(Source.depth_eq D)(Source.context_eq D)fit(Stage.price D)(Stage.children D)images).
   + exact(Rank.action G mode e w tape(v 6)n g(a 2)_ _ (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(Stage.history D)(Source.at_depth D)(fst grades)).
   + exact(Rank.action G mode e b _ (v 6)n g(Succ(a 2))_ _ (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(fst(fst(fst(fst I))))(snd(fst(Source.guard D)))(snd grades)).
Qed.
Print Assumptions run.
