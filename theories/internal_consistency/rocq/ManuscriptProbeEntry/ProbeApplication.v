(** Type the open application used in the terminal argument. Its function
    certificate and subject are arbitrary. The other certificate is the
    literal variable rule in the one-declaration context. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows HeadFacts GradeInduction.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptProbeEntry Require ProbeRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation one := (Succ Zero).
Local Abbreviation U := ProbeRaw.U.
Local Abbreviation fresh := ProbeRaw.fresh.
Local Abbreviation sum := ObserverRows.sum.
Definition registers (xs:list term) i := nth i xs Zero.
Definition fee k xs := Add (sum xs) (EquationProgram.request (head_row k (registers xs))).
Local Abbreviation row V H q := (fact H (Succ V) (fst q) (snd q)).
Lemma install G V W R H k xs (six:derives G (TypingProgram.model V R (Succ W) H))
 (room:derives G (Le (fee k xs) V))
 (inner:derives G (EquationRows.rows H (Succ V) (recursive_rows k (registers xs))))
 (outer:derives G (EquationRows.rows R (Succ W) (original k (registers xs))))
 (guard:derives G (TypingRows.condition k (registers xs))) :
 derives G (row V H (head_row k (registers xs))).
Proof.
 apply (TypingRows.install _ _ _ _ _ k (registers xs) six).
 - intros i _. eapply transitive;[apply (ObserverRows.at_sum xs i)|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room].
 - exact inner.
 - exact outer.
 - exact guard.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room].
Qed.
Definition entries c s := [
 (ctx_nil,[]);(erase_sort,[Zero;nc 0;Zero;nc 3]);
 (ctx_cons,[Zero;empty;empty;U;nc 0;Zero;universe (nc 3)]);
 (grade_zero,[empty;Zero]);(ax_var,[one;probe_types;probe_grades;nc 0;Zero;U;Zero]);
 (elim_app,[one;probe_types;probe_grades;nc 0;nc 0;U;fresh;s;fresh;c;node CVar [nc 0];Zero;Zero;one;fresh])].
Definition width c s := sum (map (fun kv=>fee (fst kv) (snd kv)) (entries c s)).
Definition bottom := prod (nc 0) (nc 0) U fresh.
Definition certificate c s := node CApplication [nc 0;nc 0;U;fresh;s;fresh;c;node CVar [nc 0]].
Local Ltac get h := first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in get r].
Lemma at_entry G V W R H c s (six:derives G(TypingProgram.model V R(Succ W)H)) (space:derives G(Le(width c s)V)):
 forall i k xs, nth_error (entries c s) i=Some(k,xs) ->
   derives G (EquationRows.rows H (Succ V) (recursive_rows k (registers xs))) ->
   derives G (EquationRows.rows R (Succ W) (original k (registers xs))) ->
   derives G (TypingRows.condition k (registers xs)) -> derives G (row V H (head_row k (registers xs))).
Proof. intros i k xs slot children original_rows test. eapply install;[exact six| |exact children|exact original_rows|exact test].
   eapply transitive;[|exact space]. unfold width.
   pose proof (ObserverRows.at_sum (map (fun kv:instruction*list term=>fee (fst kv) (snd kv)) (entries c s)) i G) as p.
   assert (at_fee: nth_error (map (fun kv:instruction*list term=>fee (fst kv) (snd kv)) (entries c s)) i=Some (fee k xs)).
   { rewrite nth_error_map,slot;reflexivity. }
   apply (nth_error_nth _ _ Zero) in at_fee;rewrite at_fee in p;exact p.
Qed.
Local Ltac write_row make at_rule F i := apply (make i (fst (at_rule i)) (snd (at_rule i)) eq_refl);
 repeat first [assumption|solve [get F]|apply eq_reflexivity|apply and_intro].
Definition prepared V H:=And (row V H (wf one probe_types probe_grades))
 (typed V H one probe_types probe_grades (node CVar [nc 0]) fresh U Zero).
Lemma prepare G V W R H c s (raw:derives G(model W R(Succ W)))
 (six:derives G(TypingProgram.model V R(Succ W) H))(raw_room:derives G(Le ProbeRaw.width W))
 (space:derives G(Le(width c s)V)):derives G(prepared V H).
Proof.
 pose proof(ProbeRaw.construct _ _ _ raw raw_room)as F;unfold ProbeRaw.facts in F.
 pose proof(at_entry _ _ _ _ _ _ _ six space)as make.
 pose (at_rule:=fun i=>nth i (entries c s) (ctx_nil,[])).
 assert (nil_context:derives G (row V H (wf Zero empty empty))) by (write_row make at_rule F 0).
 assert (erase:derives G (row V H (er Zero U (universe (nc 3))))) by (write_row make at_rule F 1).
 assert (context:derives G (row V H (wf one probe_types probe_grades))) by (write_row make at_rule F 2).
 assert (grade:derives G (row V H (grade_at probe_grades Zero Zero))) by (write_row make at_rule F 3).
 assert (variable:derives G (typed V H one probe_types probe_grades (node CVar [nc 0]) fresh U Zero)) by (write_row make at_rule F 4).
 apply and_intro;assumption.
Qed.
Theorem apply_fresh G V W R H c s (raw:derives G (model W R (Succ W)))
 (six:derives G (TypingProgram.model V R (Succ W) H))
 (raw_room:derives G (Le ProbeRaw.width W)) (space:derives G (Le (width c s) V))
 (callee:derives G (typed V H one probe_types probe_grades c s bottom one)) :
 derives G (typed V H one probe_types probe_grades (certificate c s) (ap s fresh) fresh Zero).
Proof.
 pose proof(ProbeRaw.construct _ _ _ raw raw_room)as F;unfold ProbeRaw.facts in F.
 pose proof(and_right _ _ _ (prepare _ _ _ _ _ _ _ raw six raw_room space)) as variable.
 pose proof(at_entry _ _ _ _ _ _ _ six space) as make.
 pose(at_rule:=fun i=>nth i (entries c s) (ctx_nil,[])).
 write_row make at_rule F 5.
Qed.
Print Assumptions apply_fresh.

Definition sentence := Nat.iter 6 All
 (Imp (model (Var 5) (Var 4) (Succ (Var 5)))
 (Imp (TypingProgram.model (Var 3) (Var 4) (Succ (Var 5)) (Var 2))
 (Imp (Le ProbeRaw.width (Var 5)) (Imp (Le (width (Var 1) (Var 0)) (Var 3))
 (Imp (typed (Var 3) (Var 2) one probe_types probe_grades (Var 1) (Var 0) bottom one)
      (typed (Var 3) (Var 2) one probe_types probe_grades (certificate (Var 1) (Var 0))
       (ap (Var 0) fresh) fresh Zero)))))).
Theorem universal : derives [] sentence.
Proof. do 6 apply all_intro;do 5 apply imp_intro;eapply apply_fresh;
 [do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions universal.
