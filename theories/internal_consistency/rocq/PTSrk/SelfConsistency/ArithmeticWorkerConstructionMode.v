(** Three uses of the same constructive replacement induction: unchanged
    inputs, equal cutoffs for typed binder lifting, and the successor input
    cutoff required by substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCallBounds ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticEnvironmentAlignmentLift.
Module ArithmeticWorkerConstructionMode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Inductive mode:=Mapped|SameCutoff|NextCutoff.
Definition input_index q k:=match q with NextCutoff=>Succ k|_=>k end.
Lemma index_rename q k f : rename_term f (input_index q k)=input_index q (rename_term f k).
Proof. destruct q;reflexivity. Qed.
Lemma index_subst q k f : subst_term f (input_index q k)=input_index q (subst_term f k).
Proof. destruct q;reflexivity. Qed.
Lemma index_successor q k : input_index q (Succ k)=Succ (input_index q k).
Proof. destruct q;reflexivity. Qed.
Definition environment q P k E F:=match q with
 |Mapped=>mapped P k E F|_=>aligned P (input_index q k) k E F end.
Definition input q P k t s:=match q with
 |Mapped=>Eq t s|_=>shifted P (input_index q k) t s end.
Lemma environment_bounded q P k E F : bounded (environment q P k E F).
Proof. destruct q;[apply mapped_bounded|apply aligned_bounded|apply aligned_bounded]. Qed.
Lemma input_bounded q P k t s : bounded (input q P k t s).
Proof. destruct q;[constructor|apply shifted_bounded|apply shifted_bounded]. Qed.
Lemma environment_rename q P k E F f : rename_formula f (environment q P k E F)=environment q (rename_parameters f P) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. destruct q;unfold environment;rewrite ?mapped_rename,?aligned_rename;reflexivity. Qed.
Lemma environment_subst q P k E F f : subst_formula f (environment q P k E F)=environment q (subst_parameters f P) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. destruct q;unfold environment;rewrite ?mapped_subst,?aligned_subst;reflexivity. Qed.
Lemma input_rename q P k t s f : rename_formula f (input q P k t s)=input q (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f s).
Proof. destruct q;unfold input;rewrite ?shifted_rename;reflexivity. Qed.
Lemma input_subst q P k t s f : subst_formula f (input q P k t s)=input q (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f s).
Proof. destruct q;unfold input;rewrite ?shifted_subst;reflexivity. Qed.
Definition environment_lift G q P k E F X Y (HM:derives G (conditions P))
 (BK:derives G (Le (Succ (Succ k)) (worker_bound P)))
 (BX:derives G (Le (ArithmeticHereditaryNaturalityMode.lifted X) (worker_bound P)))
 (BY:derives G (Le (ArithmeticHereditaryNaturalityMode.lifted Y) (worker_bound P)))
 (HE:derives G (environment q P k E F))
 (HX:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.EnvShift) [E;X]))
 (HY:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.EnvShift) [F;Y])) :
 derives G (environment q P (Succ k) (ArithmeticHereditaryNaturalityMode.lifted X) (ArithmeticHereditaryNaturalityMode.lifted Y)).
Proof. destruct q.
 - exact (ArithmeticHereditaryNaturalityMode.environment_lift G false P k E F X Y HM BK BX BY HE HX HY).
 - eapply ArithmeticEnvironmentAlignmentLift.lift;
   [exact (alignment_conditions G P HM)|apply forget_successor;exact BK|apply forget_successor;exact BK|exact (zero_guard G P HM)|exact BX|exact BY|exact HE|exact HX|exact HY].
 - exact (ArithmeticHereditaryNaturalityMode.environment_lift G true P k E F X Y HM BK BX BY HE HX HY).
Defined.
End ArithmeticWorkerConstructionMode.
Print Assumptions ArithmeticWorkerConstructionMode.environment_lift.
