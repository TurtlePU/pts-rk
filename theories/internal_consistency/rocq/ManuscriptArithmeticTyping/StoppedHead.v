(** The bounded head-normal condition. At an application the immediate
    operator must be neutral. At other subject shapes there is no test. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation up := ArithmeticClauseFormula.up.
Definition stopped V H t := ArithmeticBoundedQuantifierBlocks.alls 2 V
 (Imp (Eq (up 2 t) (ap (Var 1) (Var 0))) (inert (up 2 V) (up 2 H) (Var 1))).
Lemma stop_sub V H t f : subst_formula f (stopped V H t)=stopped (subst_term f V) (subst_term f H) (subst_term f t).
Proof.
 unfold stopped,inert,ap;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst,
 ArithmeticContextInsertionSyntax.binary_subst;cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma stop_ren V H t f : rename_formula f (stopped V H t)=stopped (rename_term f V) (rename_term f H) (rename_term f t).
Proof.
 unfold stopped,inert,ap;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite fact_rename,
 ArithmeticBinaryConstructors.binary_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma small V H t : bounded (stopped V H t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply fact_bounded]. Qed.
Lemma operator G V H t s u (N:derives G(stopped V H t)) (F:derives G(Le s V))
 (U:derives G(Le u V)) (E:derives G (Eq t (ap s u))) : derives G (inert V H s).
Proof.
 pose (v:=fun i=>nth i [u;s] Zero).
 assert (B:forall i,i<2->derives G(Le (v i) V)) by (intros [|[|i]] l;[exact U|exact F|lia]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ v B N) as P.
 unfold inert,ap in P;cbn [subst_formula] in P;rewrite fact_subst,ArithmeticContextInsertionSyntax.binary_subst in P;
 cbn [map subst_term] in P;rewrite !ArithmeticLocalAssignments.assign_up in P.
 exact (imp_elim _ _ _ P E).
Qed.
