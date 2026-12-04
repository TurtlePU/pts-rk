(** A single fixed-height setup suffices for the fresh application. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTermTowerBounds
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticTypedVariable
 ArithmeticContextInsertionSyntax ArithmeticTreeCodes ArithmeticSerializationBounds.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows HeadFacts.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation ht := ArithmeticTermTowerBounds.height.
Lemma raw_closed s : subst_term s ProbeRaw.width = ProbeRaw.width.
Proof.
 unfold ProbeRaw.width,ObserverRows.sum,ProbeRaw.requests;cbn [fold_right subst_term].
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticSerializationBounds.limit_subst;reflexivity.
Qed.
Local Abbreviation st := subst_term.
Lemma sum_sub xs f:st f (ObserverRows.sum xs)=ObserverRows.sum (map (st f) xs).
Proof. induction xs;cbn [ObserverRows.sum fold_right st map];congruence. Qed.
Lemma reg_sub xs i f:st f (ProbeApplication.registers xs i)=ProbeApplication.registers (map (st f) xs) i.
Proof. revert i;induction xs;intros [|i];cbn [ProbeApplication.registers map nth];try reflexivity;apply IHxs. Qed.
Local Opaque invoke unary binary codes nc atom ArithmeticTreeCodes.pair_term ProbeApplication.registers.
Lemma head_sub k xs f:st f (EquationProgram.request (head_row k (ProbeApplication.registers xs)))=
 EquationProgram.request (head_row k (ProbeApplication.registers (map (st f) xs))).
Proof.
 unfold EquationProgram.request;rewrite ArithmeticCallSyntax.invoke_subst;destruct k;
 cbv beta iota zeta delta [head_row TypingProgram.sort TypingProgram.var TypingProgram.prod TypingProgram.ap
 TypingProgram.lam TypingProgram.extend TypingProgram.node TypingProgram.er TypingProgram.typing TypingProgram.grade_at
 TypingProgram.wf TypingProgram.neutral TypingProgram.tuple TypingProgram.universe TypingProgram.pi_code
 TypingProgram.dummy fst snd map];
 repeat first [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
 rewrite TypingRows.codes_sub|rewrite TypingRows.nat_sub|rewrite TypingRows.atom_sub|rewrite reg_sub|
 progress cbn [st map]];reflexivity.
Qed.
Lemma fee_sub k xs f:st f (ProbeApplication.fee k xs)=ProbeApplication.fee k (map (st f) xs).
Proof. unfold ProbeApplication.fee;cbn [st];now rewrite sum_sub,head_sub. Qed.
Local Opaque ProbeApplication.fee.
Lemma syntax c t f:st f (ProbeApplication.width c t)=ProbeApplication.width (st f c) (st f t).
Proof.
 unfold ProbeApplication.width;rewrite sum_sub;unfold ProbeApplication.entries;cbn [map fst snd].
 rewrite !fee_sub;cbn [map].
 unfold ProbeRaw.U,ProbeRaw.fresh,HeadFacts.probe_types,HeadFacts.probe_grades,HeadFacts.empty,
 TypingProgram.extend,TypingProgram.sort,TypingProgram.var,TypingProgram.node,TypingProgram.universe,
 TypingProgram.dummy,TypingProgram.tuple,TypingProgram.lam,TypingProgram.ap.
 repeat first [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
 rewrite TypingRows.codes_sub|rewrite TypingRows.nat_sub|rewrite TypingRows.atom_sub|progress cbn [st map]];reflexivity.
Qed.
Local Transparent invoke unary binary codes nc atom ArithmeticTreeCodes.pair_term ProbeApplication.registers ProbeApplication.fee.
Theorem room G c t b (C:derives G (Le c b)) (T:derives G (Le t b)) :
 (derives G (Le ProbeRaw.width (it 1024 b)) *
  derives G (Le (ProbeApplication.width c t) (it 1024 b)))%type.
Proof.
 assert (bounds:forall i,derives G (Le (nth i [c;t] Zero) b)) by
   (intros [|[|i]];cbn [nth];first [exact C|exact T|destruct i;apply zero]).
 split.
 - eapply transitive;[rewrite <- (raw_closed (fun i=>nth i [c;t] Zero));apply ArithmeticTermTowerBounds.expression_bound,bounds|].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - pose proof (ArithmeticTermTowerBounds.expression_bound (ProbeApplication.width (Var 0) (Var 1)) G
    (fun i=>nth i [c;t] Zero) b bounds) as P.
   rewrite syntax in P;eapply transitive;[exact P|].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions room.
