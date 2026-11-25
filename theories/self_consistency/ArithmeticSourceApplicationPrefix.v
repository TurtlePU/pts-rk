(** The function and argument readbacks give a counted Standard path from
    their original application to the application of their two outputs.
    All counts use the same four independently constructed finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceSubstitutionPrefixModels ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticScopeConstructors ArithmeticHeadPathProgram ArithmeticStandardChainSyntax
 ArithmeticCommonStandardChain ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSourceApplicationPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation counted:=ArithmeticReadbackCommonChain.counted.
Local Abbreviation path:=ArithmeticSourceSubstitutionPrefixModels.path.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation sq:=ArithmeticStandardProgram.query.
Local Abbreviation hq:=ArithmeticHeadPathProgram.query.
Local Abbreviation base:=ArithmeticSourceSubstitutionPrefixModels.base.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition site P:=Add (base P) (iterate 256 (normal_bound P)).
Lemma site_ren P f:rn f (site P)=site (rename_parameters f P).
Proof. unfold site;cbn [rename_term];rewrite ArithmeticSourceSubstitutionPrefixModels.base_ren,iterate_rename;reflexivity. Qed.
Definition cost n f x i j F X:=sum [invoke Scope [n;app f x];hq n (app f x) Zero (app f x);sq n (app f x)(Add Zero(Add i j))(app F X)].
Lemma cost_sub n f x i j F X s:subst_term s (cost n f x i j F X)=cost (subst_term s n)(subst_term s f)(subst_term s x)(subst_term s i)(subst_term s j)(subst_term s F)(subst_term s X).
Proof. unfold cost,sum,sq,hq;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma height:ArithmeticTermTowerBounds.height (cost (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6))<=256. Proof. vm_compute;lia. Qed.
Definition enough G n f x i j F X K (BN:forall k,derives G (Le (nth k [n;f;x;i;j;F;X] Zero) K)):
 derives G (Le (cost n f x i j F X) (iterate 256 K)).
Proof. pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)) G _ K BN) as b;rewrite cost_sub in b;eapply transitive;[exact b|apply height_monotone;exact height]. Defined.
Local Ltac field pf:=first [exact pf|exact (and_left _ _ _ pf)|let z:=constr:(and_right _ _ _ pf) in field z].
Definition in_chain G P n f d F x g X R N H S i j (CM:derives G (common (site P) R N H S)) (df:derives G (read P n f d F)) (dx:derives G (read P n x g X))
 (SF:derives G (fact R (Succ(site P)) Scope [n;f])) (SX:derives G (fact R (Succ(site P)) Scope [n;x]))
 (I:derives G (Le i d)) (J:derives G (Le j g)) (CF:derives G (std (site P) S n f i F)) (CX:derives G (std (site P) S n x j X)):
 derives G (path (site P) R S n (app f x)(app F X)(Add d g)).
Proof.
 pose (field_read:=ArithmeticSourceSubstitutionReadbackPrice.read_field G P).
 assert (f1:forall k,derives G (Le (nth k [n;f;x;i;j;F;X] Zero) (normal_bound P))).
 { intros [|[|[|[|[|[|[|k]]]]]]];cbn [nth];[exact (field_read _ _ _ _ 0 df)|exact (field_read _ _ _ _ 1 df)|exact (field_read _ _ _ _ 1 dx)|
 eapply transitive;[exact I|exact (field_read _ _ _ _ 2 df)]|eapply transitive;[exact J|exact (field_read _ _ _ _ 2 dx)]|
 exact (field_read _ _ _ _ 3 df)|exact (field_read _ _ _ _ 3 dx)|destruct k;apply zero]. }
 assert (B:derives G (Le (cost n f x i j F X) (site P))) by (eapply transitive;[eapply enough;exact f1|apply ArithmeticDigitBounds.extend_left]).
 pose (W:=site P);apply and_intro.
 - eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode W R n f x);[eapply ArithmeticStandardChainSyntax.original;exact CM|exact SF|exact SX|].
   eapply transitive with (t:=cost n f x i j F X);[unfold cost;ArithmeticFusedZeroSelection.pick|exact B].
 - eapply ArithmeticReadbackCommonChain.counted_intro with (i:=Add Zero(Add i j));[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact (ArithmeticAdditionOrder.monotone _ _ _ _ _ I J)]|].
   eapply (ArithmeticStandardConstructors.binary_intro G W H (Succ W) S ArithmeticBinaryConstructors.AppNode 4 n (app f x) Zero i j f x F X);[reflexivity|eapply ArithmeticStandardChainSyntax.standard;exact CM|exact CF|exact CX| |].
   + eapply ArithmeticHeadPathProgram.identity;[eapply ArithmeticStandardChainSyntax.head;exact CM|eapply transitive with (t:=cost n f x i j F X);[unfold cost;ArithmeticFusedZeroSelection.pick|exact B]].
   + eapply transitive with (t:=cost n f x i j F X);[unfold cost;ArithmeticFusedZeroSelection.pick|exact B].
Defined.
Definition bounded G W S n t k v A (H:derives G (counted W S n t k v))
 (go:forall J f i,ArithmeticFusedZeroFrameWitnesses.move G J f->derives J (Le i (rn f k))->derives J (std (rn f W)(rn f S)(rn f n)(rn f t) i (rn f v))->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact H|];eapply (go _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Local Ltac move_fact m H rule:=let h:=fresh in pose proof (m _ H) as h;rewrite rule in h;rewrite ?site_ren in h;exact h.
Local Ltac goal_ren:=rewrite ArithmeticSourceSubstitutionPrefixModels.path_ren,site_ren,!ArithmeticBinaryConstructors.binary_rename.
Definition after_left G P n f d F x g X R N H S i (CM:derives G (common (site P) R N H S)) (df:derives G (read P n f d F)) (dx:derives G (read P n x g X))
 (SF:derives G (fact R (Succ(site P)) Scope [n;f])) (SX:derives G (fact R (Succ(site P)) Scope [n;x]))
 (I:derives G (Le i d)) (CF:derives G (std (site P) S n f i F)) (CX:derives G (counted (site P) S n x g X)):
 derives G (path (site P) R S n (app f x)(app F X)(Add d g)).
Proof.
 eapply bounded;[exact CX|];intros K h j m J V;goal_ren;rewrite site_ren in V.
 eapply (in_chain _ (rename_parameters h P) _ _ _ _ _ _ _ _ _ _ _ (rn h i) j);[move_fact m CM ArithmeticStandardChainSyntax.common_rename|move_fact m df ArithmeticTypedSourcePackets.read_rename|move_fact m dx ArithmeticTypedSourcePackets.read_rename|
 pose proof (m _ SF) as z;rewrite fact_rename in z;cbn [rename_term] in z;rewrite site_ren in z;exact z|
 pose proof (m _ SX) as z;rewrite fact_rename in z;cbn [rename_term] in z;rewrite site_ren in z;exact z|
 exact (m _ I)|exact J|move_fact m CF ArithmeticStandardProgram.fact_rename|exact V].
Defined.
Theorem original G P n f d F x g X R N H S (M:derives G (conditions P)) (CM:derives G (common (site P) R N H S)) (df:derives G (read P n f d F)) (dx:derives G (read P n x g X)):
 derives G (path (site P) R S n (app f x)(app F X)(Add d g)).
Proof.
 pose proof (ArithmeticUniformSubstitutionReadback.readback_capacity G (syntax_bound P)(normal_bound P)(site P) (ArithmeticAdditionCancellation.extend_right G _ _)) as cap.
 pose proof (ArithmeticReadbackCommonChain.export G (syntax_bound P)(normal_bound P)(syntax_table P)(normal_table P)(site P) R N H S n f d F ltac:(apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (normal_model _ _ M)|exact df]]) CM cap) as outF.
 pose proof (ArithmeticReadbackCommonChain.export G (syntax_bound P)(normal_bound P)(syntax_table P)(normal_table P)(site P) R N H S n x g X ltac:(apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (normal_model _ _ M)|exact dx]]) CM cap) as outX.
 eapply bounded;[do 3 eapply and_right;exact outF|];intros K h i m I V;goal_ren;rewrite site_ren in V.
 pose proof (m _ outF) as F0;rewrite ArithmeticReadbackCommonChain.result_rename,site_ren in F0.
 pose proof (m _ outX) as X0;rewrite ArithmeticReadbackCommonChain.result_rename,site_ren in X0.
 eapply after_left;[move_fact m CM ArithmeticStandardChainSyntax.common_rename|move_fact m df ArithmeticTypedSourcePackets.read_rename|move_fact m dx ArithmeticTypedSourcePackets.read_rename|
 field F0|field X0|exact I|exact V|field X0].
Qed.
End ArithmeticSourceApplicationPrefix.
Print Assumptions ArithmeticSourceApplicationPrefix.original.
