(** A selected variable retains the sorted declaration's grade through
    any allowed typed prefix, at its actual de Bruijn offset. The insertion
    witness for this particular length is constructed in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampRequest
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier ArithmeticIndexOffset
 ArithmeticRankStampOffsetGrade ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetReamount ArithmeticOffsetContextData ArithmeticSourceModelWitnesses.
Module ArithmeticRankStampPrefixGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticRankStampRequest.ArithmeticRankStampRequest.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation name:=(unary TVar).
Local Abbreviation base P n D t A:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;A]).
Local Abbreviation seed P:=(ArithmeticOffsetContextData.seed (contexts P)).
Theorem through G P Y n D d E A a v i c T g S U b h e r (M:derives G (conditions P))
 (Y0:derives G (ArithmeticTypedSourceTransfer.models Y)) (BD:derives G (Le d (amount P))) (BE:derives G (Le E (seed P)))
 (PR:derives G (ArithmeticTypedOffsetPrefix.state P n D d E)) (L:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
 (DA:derives G (base P n D A (Sort a))) (AV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
 (V:derives G (typing Y (Add n d) E (name c) T)) (N:derives G (number Y c (Add i d)))
 (Q:derives G (request Y (Add n d) E T g S U b h e r)):derives G (Eq g v).
Proof.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P d M BD)|].
 match goal with |-derives (?A0::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A0) end.
 pose (F:=ArithmeticTypingOffsetReamount.at_amount (rename_parameters Datatypes.S P) (shift_term d) (Var 0)).
 assert (mm:derives _ (conditions F)) by (eapply and_right;apply here).
 pose proof (m _ DA) as da;pose proof (m _ L) as l;pose proof (m _ AV) as av;rewrite fact_rename in da,l,av;cbn [map rename_term] in da,l,av;rewrite ArithmeticArgumentPruning.unary_rename in da.
 pose proof (m _ PR) as pr;rewrite ArithmeticTypedOffsetPrefix.state_rename in pr.
 pose proof (m _ V) as vv;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in vv.
 pose proof (m _ Q) as qq;rewrite request_rename in qq;pose proof (m _ N) as nn;rewrite number_rename in nn.
 pose proof (m _ Y0) as yy;rewrite ArithmeticTypedSourceTransfer.models_rename in yy.
 eapply (ArithmeticRankStampOffsetGrade.observe _ F _ (shift_term n) (shift_term D));[exact mm|exact yy| |exact l|exact da|exact av|
 apply or_right,and_intro;[apply zero|apply eq_reflexivity]|exact vv|exact nn|exact qq].
 eapply (ArithmeticTypedOffsetPrefix.realize _ F);[exact mm|eapply (ArithmeticTypingOffsetCarrier.typed_context _ F);[exact mm|exact da]|exact pr|exact (m _ BE)].
Qed.
End ArithmeticRankStampPrefixGrade.
Print Assumptions ArithmeticRankStampPrefixGrade.through.
