(** Move the right family formation from the old declaration to the new
    declaration using the two sides of the physical domain equality. *)
From Stdlib Require Import List.
From ManuscriptProductInversion Require Parent.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptBinderChangeInput Require Inputs.
From ManuscriptChangedBinders Require Change Window Funding.
From ManuscriptMeasuredBinder Require Projection.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptShiftInduction Require Emit.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation le G n m:=(derives G(Le n m)). Local Abbreviation rn:=rename_term.
Definition clock a p q:=Window.window(RuleGraph.key op a)[p;q].
Lemma clock_ren a p q f:rn f(clock a p q)=clock(act f a)(rn f p)(rn f q).
Proof. unfold clock,Window.window;cbn [rename_term]; rewrite ArithmeticCallSyntax.pair_rename,
 CutClause.key_ren,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.

Definition physical G W R lo a p q:=Intake.physical G W R lo true(Fields.regs true a(a 13)(a 12))p q Zero.
Lemma move G J f W R lo a p q(m:mv G J f)(site:physical G W R lo a p q):
 physical J(rn f W)(rn f R)(rn f lo)(act f a)(rn f p)(rn f q).
Proof.
 destruct site as [tr ds bs done];constructor.
 - pose proof(m _ tr)as H;rewrite fact_rename in H;cbn [map]in H;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in H;exact H.
 - pose proof(m _ ds)as H;unfold Joint.sides in H;cbn [rename_formula]in H;rewrite !Side.moved,!ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in H;exact H.
 - pose proof(m _ bs)as H;unfold Joint.sides in H;cbn [rename_formula]in H;rewrite !Side.moved,!ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename in H;cbn [Intake.type_of]in H;rewrite ArithmeticArgumentPruning.unary_rename in H;exact H.
 - exact tt.
Qed.

Theorem changed G W R lo a p q(raw:derives G(model W R(Succ W)))
 (gd:derives G(RuleGraph.guard W R op a))(inc:le G W lo)(key:le G(RuleGraph.digit op a[p;q])W)
 (site:physical G W R lo a p q):
 derives G(Side.saved(Funding.middle lo)(Parent.fam(Projection.product true a))(clock a p q)).
Proof.
 eapply(Supply.open_one Supply.raw G(Funding.source lo)Zero Zero);intros J f m S fee dst.
 rewrite Funding.source_ren in dst. rewrite Side.moved,Funding.middle_ren,Parent.fam_ren,clock_ren.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ gd)as guard;rewrite Generic.guards in guard.
 pose proof(m _ key)as bound;cbn [rename_formula]in bound;rewrite Emit.digit_ren in bound.
 pose(up:=transitive _ _ _ _ (m _ inc)(ArithmeticTermTowerBounds.increasing 512 J(rn f lo))).
 pose(norm:=Fields.product_source _ _ _ _ (Carriers.guards _ _ _ _ _ _ _ src dst up guard)).
 pose(actual:=move _ _ _ _ _ _ _ _ _ m site).
 pose(D:=Inputs.product_family J(rn f W)(rn f R)(rn f lo)(act f a)(rn f(a 13))(rn f(a 12))(rn f p)(rn f q)Zero S
   src dst guard (m _ inc)bound norm actual).
 pose(ds:=Intake.domains _ _ _ _ _ _ _ _ _ actual);pose(bs:=Intake.bodies _ _ _ _ _ _ _ _ _ actual).
 exact(Change.from_saved _ _ _ _ _ _ _ _ _ D(and_left _ _ _ ds)(and_right _ _ _ ds)(and_right _ _ _ bs)).
Qed.
Print Assumptions changed.
