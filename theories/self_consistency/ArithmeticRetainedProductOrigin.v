(** Raw substitution of a retained lambda and its product classifier has
    one annotation and one lifted argument, even in different finite
    observers. Its body and codomain come from the same original binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticFusedRetainedLambda ArithmeticSubstitutionNodeView
 ArithmeticSubstitutionCrossModel ArithmeticRankedSubstitutionOffset ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses
 ArithmeticSourceModelWitnesses ArithmeticFusedSpineOrigin ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedLambdaBody
 ArithmeticFusedZeroHead ArithmeticRankedSelectionOrigin ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBoundedBlockMapping.
Module ArithmeticRetainedProductOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Extend:=(binary GExtend).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ret:=ArithmeticFusedRetainedLambda.fields.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Definition subrow W R k x t y:=fact R (Succ W) Substitute [k;x;t;y].
Lemma subrow_ren W R k x t y f:rename_formula f (subrow W R k x t y)=subrow (rn f W)(rn f R)(rn f k)(rn f x)(rn f t)(rn f y).
Proof. apply fact_rename. Qed.
Definition common W R k arg C ann D E:=And (Eq ann D) (subrow W R (Succ k) arg C E).
Lemma common_ren W R k arg C ann D E f:rename_formula f (common W R k arg C ann D E)=common (rn f W)(rn f R)(rn f k)(rn f arg)(rn f C)(rn f ann)(rn f D)(rn f E).
Proof. unfold common;cbn [rename_formula];rewrite subrow_ren;reflexivity. Qed.
Theorem components G W R V S0 k x t ann b A s lift C D E (M:derives G (raw W R (Succ W))) (N:derives G (raw V S0 (Succ V)))
 (F:derives G (ret W R k x t ann b A s lift)) (T:derives G (subrow V S0 k x (Pi A C) (Pi D E))):
 derives G (common V S0 k lift C ann D E).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view _ PiNode _ _ _ _ _ _ _ N T) as view.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite common_ren.
 match goal with |- derives (?U::?K) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 3 V G U);pose proof (here K U) as h end.
 set (f:=fun i=>3+i);pose proof (m _ F) as a;rewrite ArithmeticFusedRetainedLambda.fields_ren in a.
 pose proof (m _ M) as mr;rewrite model_rename in mr;pose proof (m _ N) as ms;rewrite model_rename in ms.
 pose proof (and_left _ _ _ h) as es;unfold ArithmeticClauseFormula.up in es;rewrite binary_rename in es.
 pose proof (and_left _ _ _ (and_right _ _ _ a)) as sh;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ a))) as sr.
 pose proof (and_left _ _ _ (and_right _ _ _ h)) as sh';pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))) as sr'.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))) as sc.
 apply and_intro.
 - eapply transitivity;[eapply ArithmeticSubstitutionCrossModel.unique;[exact mr|exact ms|exact sr|exact sr']|apply symmetry;eapply binary_first;exact es].
 - eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|split;[apply symmetry;eapply binary_second;exact es|exact tt]]]].
   eapply ArithmeticRankedSubstitutionOffset.agree;[exact ms|exact mr|exact sh'|exact sh].
Qed.
Definition origin P W R V S0 k x n ctx t T ann b D E A s lift C:=
 And (ret W R k x t ann b A s lift) (And (Eq T (Pi A C)) (And (typing P (Succ n) (Extend ctx A) s C)
 (And (normal P (Succ n) s) (common V S0 k lift C ann D E)))).
Lemma origin_ren P W R V S0 k x n ctx t T ann b D E A s lift C f:
 rename_formula f (origin P W R V S0 k x n ctx t T ann b D E A s lift C)=origin (rename_parameters f P) (rn f W) (rn f R) (rn f V) (rn f S0)
 (rn f k) (rn f x) (rn f n) (rn f ctx) (rn f t) (rn f T) (rn f ann) (rn f b) (rn f D) (rn f E) (rn f A) (rn f s) (rn f lift) (rn f C).
Proof. unfold origin;cbn [rename_formula];rewrite ArithmeticFusedRetainedLambda.fields_ren,typing_rename,normal_rename,common_ren,!binary_rename;reflexivity. Qed.
Definition at_product G P W R V S0 k x n ctx t T ann b D E A s lift C (MP:derives G (conditions P))
 (M:derives G (raw W R (Succ W))) (N:derives G (raw V S0 (Succ V))) (F:derives G (ret W R k x t ann b A s lift))
 (EQ:derives G (Eq T (Pi A C))) (TY:derives G (typing P n ctx t T)) (NF:derives G (normal P n t))
 (Q:derives G (subrow V S0 k x T (Pi D E))):derives G (origin P W R V S0 k x n ctx t T ann b D E A s lift C).
Proof.
 pose proof (and_left _ _ _ F) as et.
 assert (nf:derives G (normal P n (Lam A s))) by (eapply ArithmeticFactTransport.transport;[|exact NF];split;[apply eq_reflexivity|split;[exact et|exact tt]]).
 assert (ty:derives G (typing P n ctx (Lam A s) (Pi A C))) by (eapply ArithmeticFactTransport.transport;[|exact TY];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact et|split;[exact EQ|exact tt]]]]).
 assert (q:derives G (subrow V S0 k x (Pi A C) (Pi D E))) by (eapply ArithmeticFactTransport.transport;[|exact Q];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]]).
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ n ctx A s A C (normal_model _ _ MP) (ArithmeticFusedZeroHead.first _ _ LamNode _ _ _ MP nf) ty) as hb.
 apply and_intro;[exact F|apply and_intro;[exact EQ|apply and_intro;[eapply and_right;exact hb|apply and_intro;[exact (ArithmeticFusedZeroHead.second _ _ LamNode _ _ _ MP nf)|exact (components _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N F q)]]]].
Qed.
Theorem select G P W R V S0 k x n ctx t T ann b D E A s lift (MP:derives G (conditions P))
 (M:derives G (raw W R (Succ W))) (N:derives G (raw V S0 (Succ V))) (F:derives G (ret W R k x t ann b A s lift))
 (TY:derives G (typing P n ctx t T)) (NF:derives G (normal P n t)) (Q:derives G (subrow V S0 k x T (Pi D E))) :
 derives G (BEx T (origin (rename_parameters S P) (rn S W)(rn S R)(rn S V)(rn S S0)(rn S k)(rn S x)(rn S n)(rn S ctx)
 (rn S t)(rn S T)(rn S ann)(rn S b)(rn S D)(rn S E)(rn S A)(rn S s)(rn S lift)(Var 0))).
Proof.
 pose proof (and_left _ _ _ F) as et.
 assert (t0:derives G (typing P n ctx (Lam A s) T)) by (eapply ArithmeticFactTransport.transport;[|exact TY];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact et|split;[apply eq_reflexivity|exact tt]]]]).
 assert (n0:derives G (normal P n (Lam A s))) by (eapply ArithmeticFactTransport.transport;[|exact NF];split;[apply eq_reflexivity|split;[exact et|exact tt]]).
 pose proof (ArithmeticFusedSpineOrigin.classifier G P n ctx A s T MP t0 n0) as chosen.
 refine (ArithmeticBoundedBlockMapping.map_block 1 T G _ _ _ chosen).
 match goal with |-derives (?U::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 1 G T U) end.
 eapply at_product.
 all:first [let z:=fresh in pose proof (m _ MP) as z;rewrite conditions_rename in z;exact z
 |let z:=fresh in pose proof (m _ M) as z;rewrite model_rename in z;exact z
 |let z:=fresh in pose proof (m _ N) as z;rewrite model_rename in z;exact z
 |let z:=fresh in pose proof (m _ F) as z;rewrite ArithmeticFusedRetainedLambda.fields_ren in z;exact z
 |apply here
 |let z:=fresh in pose proof (m _ TY) as z;rewrite typing_rename in z;exact z
 |let z:=fresh in pose proof (m _ NF) as z;rewrite normal_rename in z;exact z
 |let z:=fresh in pose proof (m _ Q) as z;rewrite subrow_ren,binary_rename in z;exact z].
Qed.
End ArithmeticRetainedProductOrigin.
Print Assumptions ArithmeticRetainedProductOrigin.components.
Print Assumptions ArithmeticRetainedProductOrigin.at_product.
Print Assumptions ArithmeticRetainedProductOrigin.select.
