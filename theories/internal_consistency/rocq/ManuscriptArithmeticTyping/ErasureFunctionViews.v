(** Invert the five Code clauses of the joint table, retaining their local
    assignments and their recursive and original rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticRelativeHornCases ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Definition erases V H n t u := fact H (Succ V) Code [n;t;u].
Lemma erases_ren V H n t u f : rename_formula f (erases V H n t u)=
 erases (rn f V) (rn f H) (rn f n) (rn f t) (rn f u).
Proof. unfold erases;rewrite fact_rename;reflexivity. Qed.
Lemma transport_input G V H n t u p s (N:derives G(Eq n p)) (T:derives G(Eq t s))
 (D:derives G(erases V H n t u)) : derives G(erases V H p s u).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [n;t;u]);[|exact D].
 split;[exact N|split;[exact T|split;[apply eq_reflexivity|exact tt]]]. Qed.
Definition rules := [erase_sort;erase_var;erase_pi;erase_lam;erase_app].
Lemma group : plan Code TypingProgram.program (map TypingProgram.clause rules).
Proof. cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program
 EquationProgram.instructions rules map List.app]; repeat first
 [apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma family_code : family rules Code.
Proof. intros k I;cbn in I;repeat destruct I as [<-|I];solve [reflexivity|contradiction]. Qed.
Inductive shape := esort | evar | epi | elam | eapp.
Definition rule s := match s with esort=>erase_sort | evar=>erase_var | epi=>erase_pi
 | elam=>erase_lam | eapp=>erase_app end.
Definition full s a := nth 1 (snd (head_row (rule s) a)) Zero.
Definition raw s a := nth 2 (snd (head_row (rule s) a)) Zero.
Definition acted f (a:nat->term) i := rn f (a i).
Local Ltac rename_tree :=
 unfold TypingProgram.prod,pi_code,universe,TypingProgram.tuple,lam,ap,var,sort,dummy;
 repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];
 reflexivity.
Lemma full_ren s a f : rn f (full s a)=full s (acted f a).
Proof. destruct s;cbn [full rule head_row er snd nth];rename_tree. Qed.
Lemma raw_ren s a f : rn f (raw s a)=raw s (acted f a).
Proof. destruct s;cbn [raw rule head_row er snd nth];rename_tree. Qed.
Definition sites G V R m H s a :=
 (premises G H (Succ V) (recursive_rows (rule s) a) *
  premises G R m (original (rule s) a))%type.
Definition move_query f (q:opcode * list term) := (fst q,map (rn f) (snd q)).
Lemma move_premises G J f H n qs (mv:moves G J f) (D:premises G H n qs) :
 premises J (rn f H) (rn f n) (map (move_query f) qs).
Proof.
 intros i o ys L;rewrite nth_error_map in L.
 destruct (nth_error qs i) as [[op xs]|] eqn:E;inversion L;subst.
 pose proof (mv _ (D _ _ _ E)) as F;rewrite fact_rename in F;exact F.
Qed.
Lemma move_sites G J f V R m H s a (mv:moves G J f) (D:sites G V R m H s a) :
 sites J (rn f V) (rn f R) (rn f m) (rn f H) s (acted f a).
Proof.
 destruct D as [C O];split.
 - replace (recursive_rows (rule s) (acted f a)) with (map (move_query f) (recursive_rows (rule s) a))
     by (destruct s;reflexivity). exact (move_premises _ _ _ _ _ _ mv C).
 - replace (original (rule s) (acted f a)) with (map (move_query f) (original (rule s) a))
     by (destruct s;reflexivity). exact (move_premises _ _ _ _ _ _ mv O).
Qed.
Lemma inspect_code G V R m H n t u Z (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n t u))
 (use:forall J f s a, moves G J f -> derives J(Eq (a 0) (rn f n)) ->
   derives J(Eq (full s a) (rn f t)) -> derives J(Eq (raw s a) (rn f u)) ->
   sites J (rn f V) (rn f R) (rn f m) (rn f H) s a -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (inspect _ _ _ _ _ rules _ _ _ group family_code M P).
 intros k I;destruct k;cbn in I;try solve [exfalso;intuition discriminate].
 all:intros J f a mv F C O.
 all:let open_case s := exact (use J f s a mv (F 0) (F 1) (F 2) (C,O)) in
   first [open_case esort|open_case evar|open_case epi|open_case elam|open_case eapp].
Qed.
Lemma inspect_shape G V R m H n s a u Z (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n (full s a) u))
 (use:forall J f b, moves G J f -> derives J(Eq (b 0) (rn f n)) ->
   derives J(Eq (full s b) (full s (acted f a))) -> derives J(Eq (raw s b) (rn f u)) ->
   sites J (rn f V) (rn f R) (rn f m) (rn f H) s b -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (inspect_code _ _ _ _ _ _ _ _ _ M P).
 intros J f k b mv N T U S;rewrite full_ren in T.
 destruct s,k;first [exact (use J f b mv N T U S)|
 apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact T];discriminate].
Qed.
