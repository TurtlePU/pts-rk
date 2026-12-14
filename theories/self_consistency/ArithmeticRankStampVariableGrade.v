(** Recover the grade at an occurrence of an original de Bruijn variable
    from the sorted declaration selected by the genuine context lookup.
    Source typing and declaration evidence may come from different tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTypingNormality ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFusedZeroApplicationClosure ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampRequest ArithmeticRankStampTransport ArithmeticTypedSourceTransfer ArithmeticGreedyClassifierGrades ArithmeticTypingLeafValues
 ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticArgumentPruning ArithmeticTypedSourceRankedPrefix ArithmeticTypedSourcePackets
 ArithmeticTypedSourceImages ArithmeticTypedSourceImagePrefix ArithmeticTypedSortRule ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.
Module ArithmeticRankStampVariableGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticGreedyClassifierGrades.ArithmeticGreedyClassifierGrades ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation name:=(unary TVar).
Local Abbreviation Sort:=(unary TSort).
Definition lift_request G P Q n D T g A B a i b j (M:derives G (inc P Q)) (H:derives G (request P n D T g A B a i b j)):
 derives G (request Q n D T g A B a i b j).
Proof.
 eapply or_elim;[exact H|apply or_left,here|]. eapply or_elim;[apply here|apply or_right,or_left;eapply lift_sort;[do 2 apply under;exact M|apply here]|].
 match goal with |-derives (?F::?K) _=>pose proof (here K F) as D0 end.
 apply or_right,or_right,and_intro;[exact (and_left _ _ _ D0)|apply and_intro;[|apply and_intro]].
 - eapply lift_sort;[do 2 apply under;exact M|exact (and_left _ _ _ (and_right _ _ _ D0))].
 - eapply lift_sort;[do 2 apply under;exact M|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ D0)))].
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ D0))).
Defined.
Definition include_models G P w R N T H (M:derives G (ArithmeticTypedSourceTransfer.models P))
 (Q:derives G (conditions (ArithmeticTypedModelSyntax.instance w R N T H))) (B:derives G (Le (footprint P) w)):
 derives G (inc P (ArithmeticTypedModelSyntax.instance w R N T H)).
Proof. apply and_intro;[exact M|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact Q|]].
 apply and_intro;eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]|apply ArithmeticTypedModelSyntax.syntax_cover|
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]|apply ArithmeticTypedModelSyntax.normal_cover]. Defined.
Theorem observe G P Q n D c idx T U z v g A B a i b j (MP:derives G (ArithmeticTypedSourceTransfer.models P)) (MQ:derives G (ArithmeticTypedSourceTransfer.models Q))
 (TY:derives G (typing P n D (name c) T)) (RQ:derives G (request P n D T g A B a i b j))
 (ID:derives G (number P c idx)) (LK:derives G (lookup Q D idx U))
 (S:derives G (sorted Q n D U z v)):derives G (Eq g v).
Proof.
 pose (base:=Add (normal_bound P) (syntax_bound P));pose (ws:=ArithmeticScopeCarrier.scope_limit base).
 pose (wn:=ArithmeticNormalCallBounds.both_head base base);pose (w:=Add (Add (footprint P) (footprint Q)) (Add ws wn)).
 assert (PL:derives G (Le (footprint P) w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]).
 assert (QL:derives G (Le (footprint Q) w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]).
 assert (SL:derives G (Le ws w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert (NL:derives G (Le wn w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w);intros K f R Z T0 H m _ _ _ _ big.
 pose (O:=ArithmeticTypedModelSyntax.instance (rename_term f w) R Z T0 H).
 pose proof (m _ MP) as mm;rewrite ArithmeticTypedSourceTransfer.models_rename in mm;pose proof (m _ MQ) as nn;rewrite ArithmeticTypedSourceTransfer.models_rename in nn.
 pose proof (include_models K (rename_parameters f P) (rename_term f w) R Z T0 H mm big (m _ PL)) as L.
 pose proof (include_models K (rename_parameters f Q) (rename_term f w) R Z T0 H nn big (m _ QL)) as W.
 pose proof (m _ TY) as ty;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in ty.
 pose proof (m _ ID) as id;rewrite number_rename in id;pose proof (m _ LK) as lk;rewrite lookup_rename in lk.
 pose proof (m _ S) as so;rewrite sorted_rename in so.
 pose proof (m _ SL) as sl;cbn [rename_formula] in sl;unfold ws in sl;rewrite ArithmeticScopeCarrier.scope_limit_rename in sl.
 pose proof (m _ NL) as nl;cbn [rename_formula] in nl;unfold wn in nl;rewrite ArithmeticFusedZeroApplicationClosure.both_rename in nl.
 assert (NT:derives K (normal O (rename_term f n) (rename_term f T))).
 { eapply ArithmeticTypingNormality.type_normal;[eapply transitive;[exact sl|apply ArithmeticTypedModelSyntax.syntax_cover]|
   eapply transitive;[exact nl|apply ArithmeticTypedModelSyntax.normal_cover]|exact (and_left _ _ _ mm)|exact (original_model _ O big)|
   exact (and_right _ _ _ mm)|exact (normal_model _ O big)|exact ty]. }
 pose proof (m _ RQ) as rq;rewrite request_rename in rq.
 assert (E:derives K (Eq (rename_term f U) (rename_term f T))).
 { eapply ArithmeticTypingLeafValues.variable_value;[exact (original_model K O big)|exact (normal_model K O big)|
   eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact L|exact id]|
   eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup);[exact W|exact lk]|
   eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing);[exact L|exact ty]]. }
 cbn [rename_formula];eapply (at_sorted _ O _ _ (rename_term f U));[exact big|
 eapply normal_eq;[apply symmetry;exact E|exact NT]|
 eapply lift_sort;[exact W|exact so]|].
 eapply ArithmeticRankStampTransport.at_request;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact E|eapply lift_request;[exact L|exact rq]].
Qed.
Theorem selected G P Q n D c idx T U z v g A B a i b j (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (TY:derives G (typing P n D (name c) T)) (RQ:derives G (request P n D T g A B a i b j))
 (ID:derives G (number P c idx)) (LK:derives G (lookup Q D idx U))
 (S:derives G (sorted Q n D U z v)):derives G (Eq g v).
Proof. eapply observe;[eapply ArithmeticTypedSourceTransfer.joint;exact MP|eapply ArithmeticTypedSourceTransfer.joint;exact MQ|exact TY|exact RQ|exact ID|exact LK|exact S]. Qed.
Theorem from_prefix G P Q K W R n C D c idx T raw g A B a i b j (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (TY:derives G (typing P n D (name c) T)) (RQ:derives G (request P n D T g A B a i b j)) (ID:derives G (number P c idx))
 (PR:derives G (ArithmeticTypedSourceRankedPrefix.prefix K W R Q n C D))
 (LK:derives G (ArithmeticCheckerFacts.fact R (Succ W) Lookup [C;idx;raw])):derives G (Le g K).
Proof.
 pose proof (ArithmeticTypedSourceRankedPrefix.select_at _ _ _ _ _ _ _ _ _ _ PR LK) as H.
 set (V:=ArithmeticTypedSourcePackets.bound Q).
 pose proof (push 5 V G _ MP) as m;pose proof (push 5 V G _ MQ) as u;pose proof (push 5 V G _ TY) as t;
 pose proof (push 5 V G _ RQ) as s;pose proof (push 5 V G _ ID) as d.
 unfold raise in m,u,t,s,d;rewrite conditions_rename in m,u;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in t;
 rewrite request_rename in s;rewrite number_rename in d.
 eapply (eliminate 5 V);[|exact H]. unfold raise;cbn [rename_formula].
 match goal with |-derives (?F::?J) _=>pose proof (here J F) as EL end.
 pose proof (and_left _ _ _ EL) as D0;pose proof (and_right _ _ _ (and_right _ _ _ D0)) as IM.
 pose proof (and_left _ _ _ (and_right _ _ _ D0)) as NZ.
 eapply left_equality;[apply symmetry;eapply (selected _ (up_parameters 5 P) (up_parameters 5 Q));
  [apply under;exact m|apply under;exact u|apply under;exact t|apply under;exact s|apply under;exact d|
   exact (and_left _ _ _ D0)|
   apply and_intro;[exact (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ IM)|exact NZ]]|].
 eapply transitive;[eapply ArithmeticTypedSortRule.numeral_value;[eapply (original_model _ (up_parameters 5 Q));apply under;exact u|exact NZ]|exact (and_right _ _ _ EL)].
Qed.
End ArithmeticRankStampVariableGrade.
Print Assumptions ArithmeticRankStampVariableGrade.selected.
Print Assumptions ArithmeticRankStampVariableGrade.from_prefix.
