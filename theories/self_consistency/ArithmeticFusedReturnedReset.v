(** Recover the source of the function returned by a genuine rank-one beta
    call at the same allowance used by the original contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCallBounds ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedSingleOperations ArithmeticTypedDestinationCarriers
 ArithmeticTypingContext ArithmeticPushEnvironmentViews ArithmeticJointEnvironment ArithmeticFusedDataEnvironment ArithmeticFusedWorkerRow ArithmeticFusedBetaReset
 ArithmeticDomainDeductions ArithmeticNormalizedFacts ArithmeticStructuralCallBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroObserved ArithmeticFusedRankOneBeta ArithmeticFusedReturnedFrameChoice
 ArithmeticFusedReturnedOrigin ArithmeticFusedObservedReturn ArithmeticFusedBinderAssembly.
Module ArithmeticFusedReturnedReset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedRankOneBeta.ArithmeticFusedRankOneBeta.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation src:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation fact P op xs:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ(worker_bound P)) op xs).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation origin:=ArithmeticFusedReturnedOrigin.origin.
Local Abbreviation nn:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition identity G K n u I (M:derives G (conditions K)) (P:derives G (fact K Push [Zero;n;u;ext I u])):
 derives G (fact K Identity [n;I]).
Proof.
 eapply (eliminate 1 (worker_bound K));[|exact (ArithmeticPushEnvironmentViews.base_view G (worker_bound K) (syntax_table K)(Succ(syntax_bound K))(worker_table K) n u (ext I u) (worker_model _ _ M) P)].
 unfold raise;rewrite ArithmeticHereditaryFacts.fact_rename.
 match goal with |-derives (?F::?J) _=>pose proof (and_left _ _ _ (here J F)) as eq end.
 unfold up in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here];split;[apply eq_reflexivity|split;[apply symmetry;eapply ArithmeticBinaryConstructors.binary_first;exact eq|exact tt]].
Qed.
Definition concrete G O K J n D Ann t A C arg I a b X Z c j (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MJ:derives G (conditions J))
 (ROOM:derives G (R.room O K J n D Ann t A C arg)) (WF:derives G (wf K n D))
 (TY:derives G (typing O (Succ n)(ext D A) t C)) (NF:derives G (nn O (Succ n) t))
 (TC:derives G (typing O (Succ n)(ext D A) C (sort c))) (NC:derives G (grd O c j))
 (BE:derives G (Le (ext I arg) (R.maximum_env n arg)))
 (PU:derives G (fact K Push [Zero;n;arg;ext I arg]))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K (ArithmeticFusedDataEnvironment.limit n D A arg) Zero (Succ n) (ext D A) n D (ext I arg)))
 (APP:derives G (fact J Apply [Succ Zero;n;lam Ann t;arg;lam a b])) (USE:derives G (typing J n D (lam a b)(pi X Z))):
 derives G (origin O J (Succ n)(ext D A) n D t C j X Z).
Proof.
 pose proof (and_left _ _ _ ROOM) as fs;pose proof (and_left _ _ _ (and_right _ _ _ ROOM)) as fw;pose proof (and_right _ _ _ (and_right _ _ _ ROOM)) as fn.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ (Succ n)(ext D A) t C (normal_model _ _ MO) TY) as wo.
 assert (old:derives G (ArithmeticFusedZeroObserved.room O K J (Succ n)(ext D A) n D (R.maximum_env n arg) (ArithmeticFusedDataEnvironment.limit n D A arg))).
 { apply and_intro;[eapply transitive;[|exact fw]|apply and_intro;[eapply transitive;[|exact fs]|eapply transitive;[|exact fn]]];unfold R.expense;ArithmeticFusedZeroSelection.pick. }
 eapply (ArithmeticFusedObservedReturn.application G O K J (Succ n)(ext D A) n D (R.maximum_env n arg)(ArithmeticFusedDataEnvironment.limit n D A arg)
 I arg t C c j Ann a b X Z);[repeat (apply and_intro;[first [assumption]|]);exact EG|exact TY|exact NF|exact TC|exact NC| |exact APP|exact USE].
 eapply (ArithmeticTypedDestinationCarriers.worker G K J Identity);[exact MK|exact MJ|eapply transitive;[|exact fs];unfold R.expense;ArithmeticFusedZeroSelection.pick|
 eapply transitive;[|exact fw];unfold R.expense;ArithmeticFusedZeroSelection.pick|exact (identity _ _ _ _ _ MK PU)].
Qed.
Theorem previous G H J n D Ann t A C arg av bv a b X Z c j
 (HM:derives G (ArithmeticTypedSingleSetup.conditions H)) (MJ:derives G (conditions J))
 (ROOM:derives G (R.room (src H)(dst H) J n D Ann t A C arg))
 (TU:derives G (typing (ArithmeticTypedSingleSetup.source H) n D arg A))
 (L:derives G (ArithmeticFusedBetaReset.lower H Zero n D Ann t A C arg av bv))
 (TC:derives G (typing (src H) (Succ n)(ext D A) C (sort c))) (NC:derives G (grd (src H) c j))
 (APP:derives G (fact J Apply [Succ Zero;n;lam Ann t;arg;lam a b])) (USE:derives G (typing J n D (lam a b)(pi X Z))):
 derives G (origin (src H) J (Succ n)(ext D A) n D t C j X Z).
Proof.
 pose (O:=src H);pose (K:=dst H);pose proof (ArithmeticTypedSingleSetup.models G H HM) as mh.
 pose proof (ArithmeticTypedLiftSetup.new_source_model _ _ mh) as mo;pose proof (ArithmeticTypedLiftSetup.new_target_model _ _ mh) as mk.
 pose proof (ArithmeticTypedSingleOperations.target_typing G H n D arg A HM TU) as targ.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D arg A (normal_model _ _ mk) targ) as wf0.
 do 3 eapply and_right in L;pose proof (and_left _ _ _ L) as TY;eapply and_right in L;pose proof (and_left _ _ _ L) as NF;eapply and_right in L.
 eapply ex_elim;[exact L|].
 match goal with |-derives ?G1 _=>assert (mv:forall x,derives G x->derives G1 (shift_formula x)) by (intros u U;apply under,renaming;exact U) end.
 unfold shift_formula;rewrite ArithmeticFusedObservedReturn.origin_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (concrete _ (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S K)(rename_parameters Datatypes.S J)
 (shift_term n)(shift_term D)(shift_term Ann)(shift_term t)(shift_term A)(shift_term C)(shift_term arg)(Var 0)(shift_term a)(shift_term b)(shift_term X)(shift_term Z)(shift_term c)(shift_term j)).
 - rewrite <-conditions_rename;exact (mv _ mo).
 - rewrite <-conditions_rename;exact (mv _ mk).
 - rewrite <-conditions_rename;exact (mv _ MJ).
 - rewrite <-R.room_ren;exact (mv _ ROOM).
 - pose proof (mv _ wf0) as ww;unfold shift_formula,ArithmeticNormalizedFacts.fact in ww;rewrite ArithmeticCheckerFacts.fact_rename in ww;exact ww.
 - pose proof (mv _ TY) as ty;unfold shift_formula in ty;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in ty;exact ty.
 - pose proof (mv _ NF) as nf0;unfold shift_formula in nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0;exact nf0.
 - pose proof (mv _ TC) as tc;unfold shift_formula in tc;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tc;exact tc.
 - pose proof (mv _ NC) as nc;unfold shift_formula,grd in nc;rewrite ArithmeticCheckerFacts.fact_rename in nc;exact nc.
 - unfold R.maximum_env,binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;eapply and_right;apply here|apply reflexive]].
 - eapply and_left;do 2 eapply and_right;apply here.
 - do 3 eapply and_right;apply here.
 - pose proof (mv _ APP) as app0;unfold shift_formula in app0;rewrite ArithmeticHereditaryFacts.fact_rename in app0;cbn [map] in app0;rewrite !ArithmeticBinaryConstructors.binary_rename in app0;exact app0.
 - pose proof (mv _ USE) as use0;unfold shift_formula in use0;rewrite typing_rename,!ArithmeticBinaryConstructors.binary_rename in use0;exact use0.
Qed.
End ArithmeticFusedReturnedReset.
Print Assumptions ArithmeticFusedReturnedReset.concrete.
Print Assumptions ArithmeticFusedReturnedReset.previous.
