(** At an arbitrary offset, a variable selected by an old declaration has
    its original grade. Both shifted syntax and shifted typing are built. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampRequest ArithmeticRankStampVariableGrade
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffset ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetTypeScope
 ArithmeticTypedOffsetPrefix ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticIndexOffset ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftTotality ArithmeticOffsetShiftOutputSyntax
 ArithmeticSourceModelWitnesses ArithmeticFusedFutureEntry ArithmeticFactTransport.
Module ArithmeticRankStampOffsetGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticRankStampRequest.ArithmeticRankStampRequest.
Local Abbreviation hd:=ArithmeticNormalizedProgram.slot.
Local Abbreviation Typ:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation name:=(unary TVar).
Local Abbreviation offset P k d t u:=(fact (offset_table P) (Succ (offset_bound P)) Shift [k;d;t;u]).
Local Abbreviation base P n D t A:=(fact (src_aux P) (Succ (src_bound P)) (hd Typ) [n;D;t;A]).
Local Abbreviation ins P n D E:= (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D Zero E).
Definition expose G P n k t X (C:derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) n k t))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall u,derives J (offset (rename_parameters f P) (rename_term f k)
 (amount (rename_parameters f P)) (rename_term f t) u)->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact C|];eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));do 2 eapply and_right;apply here. Defined.
Definition sort_offset G P n D t a (M:derives G (conditions P)) (T:derives G (base P n D t (Sort a))):
 derives G (offset P Zero (amount P) (Sort a) (Sort a)).
Proof.
 pose proof (ArithmeticTypingOffsetTypeScope.derive G P n D t (Sort a) M T) as S0.
 pose proof (substitution_conditions G P M) as MS;pose proof (coherence_conditions G P M) as MC.
 pose proof (ArithmeticOffsetShiftTotality.shift_total G _ _ _ _ _ (amount P) n Zero (Sort a) (input_original G P M)
   (ArithmeticOffsetShiftCoherenceSetup.original_model G _ MC) (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ MC)
   (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ MS) (amount_input_bound G P M) (zero G n) S0) as C.
 eapply (expose G P n Zero (Sort a));[exact C|]. intros J f m u O.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;rewrite ArithmeticArgumentPruning.unary_rename in O.
 rewrite fact_rename;cbn [map rename_term];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply eq_reflexivity|
 exact (ArithmeticOffsetShiftCoherenceOperations.sort_value _ _ _ _ _ _ _ _ _ (ArithmeticTypingOffsetOperations.offset_model _ _ mm) O)|exact tt].
Qed.
Definition observe G P Y n D E A a v i j c T g S U b h e r (M:derives G (conditions P)) (Y0:derives G (ArithmeticTypedSourceTransfer.models Y))
 (I:derives G (ins P n D E)) (L:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
 (DA:derives G (base P n D A (Sort a))) (AV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
 (J:derives G (ArithmeticIndexOffset.offset Zero (amount P) i j))
 (V:derives G (typing Y (Add n (amount P)) E (name c) T)) (N:derives G (number Y c j))
 (Q:derives G (request Y (Add n (amount P)) E T g S U b h e r)):derives G (Eq g v).
Proof.
 pose proof (ArithmeticTypingOffsetCarrier.subject_offset G P n D A (Sort a) Zero M (zero _ _) DA) as C.
 pose proof (sort_offset G P n D A a M DA) as SO.
 eapply (expose G P n Zero A);[exact C|]. intros K f m u O;cbn [rename_formula].
 pose (F:=rename_parameters f P);pose (Z:=ArithmeticFusedFutureEntry.readout F).
 pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 pose proof (m _ L) as lk;pose proof (m _ DA) as da;pose proof (m _ AV) as av;pose proof (m _ SO) as so.
 rewrite fact_rename in lk,da,av,so;cbn [map rename_term] in lk,da,av,so;rewrite ArithmeticArgumentPruning.unary_rename in da,so.
 pose proof (m _ I) as ii;rewrite ArithmeticOffsetContextData.insertion_rename in ii.
 pose proof (m _ J) as jj;rewrite ArithmeticIndexOffset.offset_rename in jj.
 pose proof (m _ Y0) as yy;rewrite ArithmeticTypedSourceTransfer.models_rename in yy.
 pose proof (m _ V) as vv;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in vv.
 pose proof (m _ N) as nn;rewrite number_rename in nn;pose proof (m _ Q) as qq;rewrite request_rename in qq.
 eapply (ArithmeticRankStampVariableGrade.observe K _ Z);[exact yy|apply and_intro;[exact (target_original _ F mm)|exact (target_auxiliary _ F mm)]|
 exact vv|exact qq|exact nn|eapply (ArithmeticTypingOffsetTransport.lookup_transport _ F);[exact mm|exact ii|exact lk|exact O|exact jj]|].
 apply and_intro;[eapply and_right;exact (ArithmeticTypingOffset.typing_transport K F _ _ _ _ _ _ _ _ mm da ii O so)|exact (old_fact _ F Natural _ mm av)].
Qed.
End ArithmeticRankStampOffsetGrade.
Print Assumptions ArithmeticRankStampOffsetGrade.sort_offset.
Print Assumptions ArithmeticRankStampOffsetGrade.observe.
