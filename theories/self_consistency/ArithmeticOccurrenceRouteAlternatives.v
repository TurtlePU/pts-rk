(** Shared bounded alternatives for occurrence-route induction and their witness readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteAlternatives.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Record language:=Cases {
 ar:bool->nat;
 body:bool->fs->term->term->term->term->term->fs->formula;
 body_ext:forall b p q d w n u a s v,(forall i,p i=q i)->(forall i,i<ar b->s i=v i)->body b p d w n u a s=body b q d w n u a v;
 body_ren:forall b p d w n u a s f,rename_formula f (body b p d w n u a s)=body b (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a)(ren f s);
 body_sub:forall b p d w n u a s f,subst_formula f (body b p d w n u a s)=body b (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a)(sub f s);
 body_bounded:forall b p d w n u a s,bounded (body b p d w n u a s)
}.
Section Syntax.
Variable C:language.
Local Notation count:=(ar C).
Local Notation terms:=(body C).

Definition branch ret (p:fs) d w n u a:=let k:=count ret in exists_block k (p 0)(terms ret (ren (fun i=>k+i) p)(up k d)(up k w)(up k n)(up k u)(up k a) Var).
Definition output p d w n u a:=Or (branch false p d w n u a)(branch true p d w n u a).
Lemma branch_ext b p q d w n u a (E:forall i,p i=q i):branch b p d w n u a=branch b q d w n u a.
Proof. unfold branch;rewrite (E 0);f_equal;apply (body_ext C);[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma branch_ren b p d w n u a f:rename_formula f (branch b p d w n u a)=branch b (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold branch;rewrite block_rename,(body_ren C),!up_rename;f_equal;apply (body_ext C);[intro i;apply up_rename|intros i H;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact H]. Qed.
Lemma branch_sub b p d w n u a f:subst_formula f (branch b p d w n u a)=branch b (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold branch;rewrite ArithmeticGroundHornSyntax.block_subst,(body_sub C),!lifted_up;f_equal;apply (body_ext C);[intro i;apply lifted_up|intros i H;unfold sub;cbn [subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact H]. Qed.
Lemma branch_bounded b p d w n u a:bounded (branch b p d w n u a).
Proof. apply exists_bounded,body_bounded. Qed.
Definition target:=ArithmeticRankedOccurrenceInduction.Motive (fun p d w n u a _=>output p d w n u a)
 (fun _ _ _ _ _ _ _=>ltac:(apply bounded_or;apply branch_bounded))
 (fun p q d w n u a h E=>ltac:(unfold output;rewrite !(branch_ext _ p q _ _ _ _ _ E);reflexivity))
 (fun p d w n u a h f=>ltac:(unfold output;cbn [rename_formula];rewrite !branch_ren;reflexivity))
 (fun p d w n u a h f=>ltac:(unfold output;cbn [subst_formula];rewrite !branch_sub;reflexivity)).
Definition pack G ret p d w n u a s (B:forall i,i<count ret->derives G (Le(s i)(p 0)))(O:derives G (terms ret p d w n u a s)):derives G (output p d w n u a).
Proof.
 assert (out:derives G (branch ret p d w n u a)).
 { eapply (ArithmeticWitnessAssignments.witnesses G (count ret)(p 0) _ s);[exact B|].
   rewrite (body_sub C),!assign_up,(body_ext C ret _ p _ _ _ _ _ _ s (fun i=>assign_up (count ret) s (p i)));[exact O|intros i H;unfold sub;cbn [subst_term];apply ArithmeticLocalAssignments.assign_before;exact H]. }
 destruct ret;[apply or_right|apply or_left];exact out.
Defined.
Definition open_branch G ret p d w n u a Z (O:derives G (branch ret p d w n u a))
 (go:forall K f (s:fs),ext G K f->(forall i,i<count ret->derives K (Le (s i)(rn f(p 0))))->derives K (terms ret (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a) s)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact O];unfold ArithmeticQuantifierBlocks.raise;eapply (go _ (fun i=>count ret+i) Var);[apply ArithmeticSourceModelWitnesses.under_block|intros i H;apply under;apply ArithmeticClauseAssignments.variable_bound;exact H|apply here]. Defined.
End Syntax.
End ArithmeticOccurrenceRouteAlternatives.
