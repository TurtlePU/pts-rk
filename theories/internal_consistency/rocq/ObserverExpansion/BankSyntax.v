(** A demand is a formed token with a small, checked observation of the operand.
    The collected bank covers precisely the portion scanned so far. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Rows.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteChoiceSyntax ArithmeticPairEnvelope ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuoteSlack ArithmeticPrefixRules ArithmeticFormulaActions
 ArithmeticQuantifierBlocks ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticLocalAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn := rename_term.
Local Abbreviation sh := shift_term.
Definition act f (z:nat->term) i:=rn f (z i).
Definition sub s (z:nat->term) i:=subst_term s (z i).
Definition bound (z:nat->term):=z 0.
Definition exponent B i:=ArithmeticRawExponentBudget.exponent Zero (Add B (numeral 64)) i.
Definition budget B i x:=ArithmeticPairEnvelope.envelope (exponent B i) x.
Definition limit B:=Exp(exponent B (Succ B)).
Definition dom (z:nat->term) xs:=fact (z 2)(Succ(z 1)) Context[xs].
Definition token (z:nat->term) q:=fact (z 2)(Succ(z 1)) Scope[q].
Definition mem (z:nat->term) xs q:=fact (z 2)(Succ(z 1)) Maximum[xs;q].
Definition args (z:nat->term) xs ds:=fact (z 2)(Succ(z 1)) Children[z 3;z 4;z 5;xs;ds].
Definition obs (z:nat->term) q d:=observes (z 1)(z 2)(z 3)(z 4)(z 5)q d.
Definition entry (z:nat->term) xs q := Imp (token z q) (Imp (BEx (bound z) (obs (act S z)(sh q)(Var 0))) (mem z xs q)).
Definition cover z n xs := before (entry (act S z)(sh xs)(Var 0)) n.
Definition point z n xs ds := And (budget (bound z) n xs) (And (budget (bound z) n ds)
 (And (dom z xs) (And (args z xs ds) (cover z n xs)))).
Definition bank z n := ArithmeticBoundedQuantifierBlocks.exists_block 2 (limit (bound z))
 (point (act (fun i=>2+i) z) (rn (fun i=>2+i) n) (Var 1)(Var 0)).
Definition valid z := And(ObservationProgram.model (z 1)(z 6)(z 7)(z 2))
 (And(Le(iterate 500 (limit(bound z)))(z 1))(And(Le(z 3)(bound z))(And(Le(z 4)(bound z))(Le(z 5)(bound z))))).
Lemma valid_ren z f:rename_formula f(valid z)=valid (act f z).
Proof. unfold valid;cbn [rename_formula];rewrite ArgumentSelection.model_rename,iterate_rename;reflexivity. Qed.
Lemma entry_ren z xs q f:rename_formula f(entry z xs q)=entry (act f z)(rn f xs)(rn f q).
Proof. unfold entry,token,obs,observes,mem,BEx;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term].
 unfold act;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma entry_sub z xs q s:subst_formula s(entry z xs q)=entry (sub s z)(subst_term s xs)(subst_term s q).
Proof. unfold entry,token,obs,observes,mem,BEx;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term].
 unfold act,sub;change (subst_term (lift_subst s)(rn S (z 2))) with (subst_term (lift_subst s)(sh(z 2))).
 repeat rewrite ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma cover_ren z n xs f:rename_formula f(cover z n xs)=cover (act f z)(rn f n)(rn f xs).
Proof. unfold cover;rewrite ArithmeticInductionSyntax.before_rename,entry_ren. unfold entry,token,obs,observes,mem,act,bound;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma entry_inst z xs q:inst q (entry (act S z)(sh xs)(Var 0))=entry z xs q.
Proof. unfold inst;rewrite entry_sub. unfold entry,token,obs,observes,mem,sub,act,bound;repeat rewrite instantiate_shift_term;reflexivity. Qed.
Lemma point_ren z n xs ds f:rename_formula f(point z n xs ds)=point (act f z)(rn f n)(rn f xs)(rn f ds).
Proof. unfold point,dom,args;cbn [rename_formula];rewrite !fact_rename,cover_ren;reflexivity. Qed.
Lemma lift2 f t:rn (ArithmeticClauseRenaming.ArithmeticClauseRenaming.lift_many 2 f) (rn (fun i=>2+i) t)=rn (fun i=>2+i)(rn f t).
Proof. apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma bank_ren z n f:rename_formula f(bank z n)=bank (act f z)(rn f n).
Proof. unfold bank;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren.
 unfold point,cover,entry,token,mem,obs,observes,dom,args,act,bound.
 repeat rewrite lift2;reflexivity. Qed.
Lemma get G z i xs q (h:derives G(cover z i xs)) (lt:derives G(Le(Succ q)i)): derives G(entry z xs q).
Proof. rewrite <-entry_inst;exact (ArithmeticPrefixRules.use_row _ _ _ _ h lt). Qed.
Lemma add_entry G z n xs (prev:derives G(cover z n xs)) (h:derives G(entry z xs n)):derives G(cover z (Succ n) xs).
Proof. apply ArithmeticPrefixRules.advance;[exact prev|rewrite entry_inst;exact h]. Qed.
Lemma cover_sub z n xs s:subst_formula s(cover z n xs)=cover (sub s z)(subst_term s n)(subst_term s xs).
Proof. unfold cover;rewrite ArithmeticFiniteChoiceSyntax.before_subst,entry_sub.
 unfold entry,token,obs,observes,mem,sub,act,bound;repeat rewrite ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_sub z n xs ds s:subst_formula s(point z n xs ds)=point (sub s z)(subst_term s n)(subst_term s xs)(subst_term s ds).
Proof. unfold point,dom,args;cbn [subst_formula];rewrite !fact_subst,cover_sub;reflexivity. Qed.
Lemma subst2 s t:subst_term (ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.lifts 2 s)(rn (fun i=>2+i)t)=rn (fun i=>2+i)(subst_term s t).
Proof. apply ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma bank_sub z n s:subst_formula s(bank z n)=bank(sub s z)(subst_term s n).
Proof. unfold bank;rewrite ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.block_subst,point_sub.
 unfold point,cover,entry,token,mem,obs,observes,dom,args,act,sub,bound;repeat rewrite subst2;reflexivity. Qed.
Lemma closed_point z n xs ds:bounded(point z n xs ds).
Proof. unfold point,cover,before,entry,token,obs,observes,mem,dom,args,budget,ArithmeticPairEnvelope.envelope.
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_all|apply bounded_ex|apply bounded_imp|apply fact_bounded|apply bounded_le]. Qed.
Lemma closed_bank z n:bounded(bank z n).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,closed_point. Qed.
Lemma insert2 a t:subst_term(ArithmeticLocalAssignments.assign 2 a)(rn(fun i=>2+i)t)=t.
Proof. apply ArithmeticLocalAssignments.assign_up. Qed.
Lemma save G z n xs ds (x:derives G(Le xs (limit(bound z)))) (y:derives G(Le ds(limit(bound z))))
 (data:derives G(point z n xs ds)):derives G(bank z n).
Proof. unfold bank;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>ds|_=>xs end)).
 - intros [|i] _;assumption.
 - rewrite point_sub;unfold point,cover,entry,token,mem,obs,observes,dom,args,act,sub,bound;repeat rewrite insert2;exact data.
Qed.
