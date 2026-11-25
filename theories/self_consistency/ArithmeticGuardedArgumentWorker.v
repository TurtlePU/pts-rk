(** A single substitution by a nonlambda can use the complete rank-zero
    worker, at every formation grade of the operand and for every typed
    normal body. Both worker rows carry the original raw substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticFusedBetaReset ArithmeticFusedRankOneBeta ArithmeticFusedWorkerStep ArithmeticWorkerBodyZeroOutputs
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticSubstitutionModelRecovery ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses ArithmeticFactTransport ArithmeticNormalizedFacts ArithmeticOperationLeaves.
Module ArithmeticGuardedArgumentWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation source:=ArithmeticTypedSingleSetup.source.
Local Abbreviation young:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation target:=ArithmeticTypedSingleSetup.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation sub W R U t v:=(check R (Succ W) Substitute [Zero;U;t;v]).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation done:=ArithmeticFusedWorkerStep.completed.
Local Abbreviation width:=ArithmeticFusedRankOneBeta.output.
Local Abbreviation room:=ArithmeticFusedRankOneBeta.room.
Local Abbreviation data N d n t U:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N) d n t U).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition run G H N n D A U a av t C
 (M:derives G (ArithmeticTypedSingleSetup.conditions H))(MN:derives G (conditions N))(Pay:derives G (room (young H)(target H) N n D A t A C U))
 (TA:derives G (ty (source H) n D A (srt a)))(NA:derives G (nf (source H) n A))(TU:derives G (ty (source H) n D U A))(NU:derives G (nf (source H) n U))
 (V:derives G (check (syntax_table(source H))(Succ(syntax_bound(source H))) Natural [a;av]))(Guard:derives G (Imp (lam U)(Le av Zero)))
 (T:derives G (ty (source H)(Succ n)(xt D A) t C))(Norm:derives G (nf (source H)(Succ n) t)):
 derives G (done N (width n t C U) Zero n D A t C U).
Proof.
 eapply (ArithmeticFusedRankOneBeta.at_environment G H N n D A t A C U M MN Pay TU).
 - exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Typing _ M T).
 - exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Normal _ M Norm).
 - exact (ArithmeticFusedBetaReset.construct_guarded G H Zero n D A U a av M TA NA TU NU V Guard (zero _ _)).
Qed.
Definition admissible G U av (N:derives G (Not (lam U))):derives G (Imp (lam U)(Le av Zero)).
Proof. apply imp_intro,false_elim;eapply imp_elim;[apply under;exact N|apply here]. Qed.
Definition identify G N W R d n t U v x (M:derives G (conditions N))(P:derives G (raw W R (Succ W)))(D:derives G (data N d n t U))
 (S0:derives G (ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;t;U;v]))
 (X:derives G (sub W R U t x)):derives G (Eq v x).
Proof.
 eapply ArithmeticSubstitutionModelRecovery.cross_unique;[exact (original_model _ _ M)|exact P| |exact X].
 eapply ArithmeticWorkerBodyZeroOutputs.original_fact;[apply and_intro;[exact (original_model _ _ M)|exact (worker_model _ _ M)]|exact D|exact S0].
Qed.
Definition result N n D x y:=And (ty N n D x y)(nf N n x).
Lemma result_ren N n D x y f:rename_formula f (result N n D x y)=result (rename_parameters f N)(rename_term f n)(rename_term f D)(rename_term f x)(rename_term f y).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Local Abbreviation rn:=rename_term.
Local Abbreviation output N n U t v:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;t;U;v]).
Definition determines G N n U t x:=forall J f v,ArithmeticFusedZeroFrameWitnesses.move G J f->
 derives J (output (rename_parameters f N)(rn f n)(rn f U)(rn f t) v)->derives J (Eq v (rn f x)).
Definition original G N W R d n U t x (M:derives G (conditions N))(P:derives G (raw W R (Succ W)))
 (T:derives G (data N d n t U))(S:derives G (sub W R U t x)):determines G N n U t x.
Proof.
 intros J f v mv H;pose proof (mv _ M) as md;rewrite conditions_rename in md;pose proof (mv _ P) as pd;rewrite ArithmeticCheckerFacts.model_rename in pd.
 pose proof (mv _ T) as td;rewrite ArithmeticWorkerBodyZeroOutputs.data_rename in td;pose proof (mv _ S) as sd;rewrite ArithmeticCheckerFacts.fact_rename in sd.
 exact (identify J _ _ _ _ _ _ _ v _ md pd td H sd).
Qed.
Definition universe G N d n U c (M:derives G (conditions N))(D:derives G (data N d n (srt c) U)):determines G N n U (srt c) (srt c).
Proof.
 intros J f v mv H;rewrite ArithmeticArgumentPruning.unary_rename in H|-*.
 pose proof (mv _ M) as md;rewrite conditions_rename in md;pose proof (mv _ D) as dt;rewrite ArithmeticWorkerBodyZeroOutputs.data_rename,ArithmeticArgumentPruning.unary_rename in dt.
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (original_model _ _ md)|].
 eapply ArithmeticWorkerBodyZeroOutputs.original_fact;[apply and_intro;[exact (original_model _ _ md)|exact (worker_model _ _ md)]|exact dt|exact H].
Qed.
Definition observe G N m n D A t C U x y (T:determines G N n U t x)(B:determines G N n U C y)
 (H:derives G (done N m Zero n D A t C U)):derives G (result N n D x y).
Proof.
 pose (f:=fun i=>2+i).
 eapply (eliminate 2 m);[|exact H];unfold raise;rewrite result_ren.
 match goal with |-derives (?A0::?K) _=>pose (J:=A0::K);pose proof (here K A0) as row;
 assert (mv:forall B,derives G B->derives J (rename_formula f B)) by (intros L z;apply under;exact (push 2 m G L z)) end.
 pose proof (T J f (Var 1) mv (and_left _ _ _ row)) as e;pose proof (B J f (Var 0) mv (and_left _ _ _ (and_right _ _ _ row))) as k.
 apply and_intro;eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact row| |do 4 eapply and_right;exact row];repeat first [split|exact tt|apply eq_reflexivity|exact e|exact k].
Qed.
Definition raw_result G N W R m d n D A t C U x y (M:derives G (conditions N))(P:derives G (raw W R (Succ W)))
 (TD:derives G (data N d n t U))(CD:derives G (data N d n C U))(S0:derives G (sub W R U t x))(S1:derives G (sub W R U C y))
 (H:derives G (done N m Zero n D A t C U)):derives G (result N n D x y).
Proof. exact (observe G N m n D A t C U x y (original _ _ _ _ _ _ _ _ _ M P TD S0) (original _ _ _ _ _ _ _ _ _ M P CD S1) H). Qed.
End ArithmeticGuardedArgumentWorker.
Print Assumptions ArithmeticGuardedArgumentWorker.run.
Print Assumptions ArithmeticGuardedArgumentWorker.raw_result.
