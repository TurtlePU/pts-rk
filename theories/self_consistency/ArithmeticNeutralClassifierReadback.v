(** Transport the raw codomain substitution through its two actual readbacks
    and the observed result readback. Recover both premises of the normalized
    application rule in the designated destination tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFormulaActions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticModelCarrier ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementarySubstitutionReadback ArithmeticElementarySubstitutionSquareSyntax
 ArithmeticTermTowerBounds ArithmeticElementaryForwardCapacity ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticReadbackCommonChain.
Module ArithmeticNeutralClassifierReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Definition act f (p:nat->term) i:=rn f (p i).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sub W R a b x:=(fact R (Succ W) Substitute [Zero;a;b;x]).
Local Abbreviation read N T n x h z:=(ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.ReadN [n;x;h;z]).
Local Abbreviation packed:=ArithmeticElementarySubstitutionReadbackSyntax.package.
Local Abbreviation at_table:=ArithmeticElementarySubstitutionReadbackSyntax.point.
Local Abbreviation he:=ArithmeticElementarySubstitutionReadbackSyntax.limit.
Local Abbreviation carrier:=ArithmeticElementarySubstitutionReadbackSyntax.target.
Local Abbreviation subf:=ArithmeticElementarySubstitutionReadbackSyntax.parameters.
Local Abbreviation ans:=ArithmeticElementarySubstitutionSquareSyntax.answer.
Local Abbreviation inp:=ArithmeticElementarySubstitutionReadbackSyntax.inputs.
Local Abbreviation dest:=ArithmeticElementarySubstitutionReadbackSyntax.destination.
Local Opaque model fact ArithmeticNormalizedFacts.model ArithmeticTermTowerBounds.iterate ArithmeticElementarySubstitutionReadbackSyntax.target ArithmeticElementarySubstitutionReadbackSyntax.source.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition pair W R N T n a b z x h:=And (sub W R a b x)(read N T n x h z).
Definition receipt W R N T n a b z:=exists_block 2 (Add W N)
 (pair (up 2 W)(up 2 R)(up 2 N)(up 2 T)(up 2 n)(up 2 a)(up 2 b)(up 2 z)(Var 1)(Var 0)).
Lemma pair_ren W R N T n a b z x h f:rename_formula f (pair W R N T n a b z x h)=pair (rn f W)(rn f R)(rn f N)(rn f T)(rn f n)(rn f a)(rn f b)(rn f z)(rn f x)(rn f h).
Proof. unfold pair;cbn [rename_formula];rewrite fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma pair_sub W R N T n a b z x h f:subst_formula f (pair W R N T n a b z x h)=pair (subst_term f W)(subst_term f R)(subst_term f N)(subst_term f T)(subst_term f n)(subst_term f a)(subst_term f b)(subst_term f z)(subst_term f x)(subst_term f h).
Proof. unfold pair,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma receipt_ren W R N T n a b z f:rename_formula f (receipt W R N T n a b z)=receipt (rn f W)(rn f R)(rn f N)(rn f T)(rn f n)(rn f a)(rn f b)(rn f z).
Proof. unfold receipt;rewrite ArithmeticBoundedClauseSyntax.block_rename,pair_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition close G W R N T n a b z x h (S:derives G (sub W R a b x)) (H:derives G (read N T n x h z)):derives G (receipt W R N T n a b z).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>h|_=>x end)).
 - intros [|[|i]] c;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;x;h;z] 2 H)|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ Substitute [Zero;a;b;x] 3 S)|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite pair_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Definition out (f:nat->term):=(receipt (f 24)(f 25)(f 26)(f 27)(f 14)(f 19)(f 16)(f 22)).
Definition amount G f (D:derives G (dest f)):derives G (Le (carrier f)(f 24)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|eapply and_left;do 2 eapply and_right;exact D]]. Qed.
Definition at_raw G f P a (D:derives G (dest f)) (M:derives G (model (carrier f) P (Succ(carrier f)))) (A:derives G (ans (subf f Zero P Zero Zero Zero) a)):derives G (out f).
Proof.
 assert (sub0:derives G (sub (f 24)(f 25)(f 19)(f 16) a)).
 { eapply ArithmeticModelCarrier.original_fact;[exact (amount _ _ D)|exact M|eapply and_left;exact D|eapply and_left;exact A]. }
 eapply ex_elim;[do 2 eapply and_right;exact A|].
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as h end.
 unfold shift_formula,out;rewrite receipt_ren;eapply close;[pose proof (m _ sub0) as su;rewrite fact_rename in su;exact su|exact h].
Qed.
Lemma answer_ext f g a (same:forall i,f i=g i):ans f a=ans g a.
Proof. unfold ans,ArithmeticElementarySubstitutionSquareSyntax.readback,ArithmeticElementarySubstitutionSquareSyntax.bound;rewrite (same 3),(same 2),(same 11),(same 9),(same 7),(same 18),(same 17),(same 14),(same 13);reflexivity. Qed.
Lemma parameters_ren f P g i:rn g (subf f Zero P Zero Zero Zero i)=subf (act g f) Zero (rn g P) Zero Zero Zero i.
Proof.
 destruct i as [|[|[|j]]];[exact (ArithmeticElementarySubstitutionReadbackSyntax.source_rename f g)|reflexivity|exact (ArithmeticElementarySubstitutionReadbackSyntax.target_rename f g)|].
 destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]];reflexivity.
Qed.
Definition at_model G f P (D:derives G (dest f)) (V:derives G (at_table f P)):derives G (out f).
Proof.
 assert (mp:derives G (model (carrier f) P (Succ (carrier f)))) by (eapply and_left;exact V);eapply ex_elim;[eapply and_right;exact V|].
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as a end.
 unfold shift_formula,out;rewrite receipt_ren;eapply (at_raw _ (act S f) (rn S P)(Var 0)).
 - pose proof (m _ D) as d;rewrite ArithmeticElementarySubstitutionReadbackSyntax.destination_rename in d;exact d.
 - pose proof (m _ mp) as pm;rewrite (model_rename (carrier f) P (Succ (carrier f)) S) in pm;cbn [rename_term] in pm;rewrite (ArithmeticElementarySubstitutionReadbackSyntax.target_rename f S) in pm;exact pm.
 - rewrite <-(answer_ext (fun z=>shift_term (subf f Zero P Zero Zero Zero z)) (subf (act S f) Zero (rn S P) Zero Zero Zero)(Var 0)(parameters_ren f P S));exact a.
Qed.
Theorem square G f (I:derives G (inp f)):derives G (out f).
Proof.
 pose proof (ArithmeticElementarySubstitutionReadbackSyntax.destination_models _ _ I) as dest0.
 eapply ex_elim;[exact (ArithmeticElementarySubstitutionReadback.construct _ _ I)|].
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as p end.
 unfold shift_formula,out;rewrite receipt_ren;eapply (at_model _ (act S f)(Var 0));[pose proof (m _ dest0) as d;rewrite ArithmeticElementarySubstitutionReadbackSyntax.destination_rename in d;exact d|exact p].
Qed.
Definition open_receipt G W R N T n a b z X (P:derives G (receipt W R N T n a b z))
 (use:forall J f x h,ext G J f->derives J (sub (rn f W)(rn f R)(rn f a)(rn f b) x)->derives J (read (rn f N)(rn f T)(rn f n) x h (rn f z))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P];unfold raise.
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (Add W N) U);pose proof (here K U) as p end.
 exact (use _ _ (Var 1)(Var 0) m (and_left _ _ _ p)(and_right _ _ _ p)).
Qed.
End ArithmeticNeutralClassifierReadback.
Print Assumptions ArithmeticNeutralClassifierReadback.square.
