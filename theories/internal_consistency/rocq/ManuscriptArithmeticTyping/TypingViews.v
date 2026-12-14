(** Read exactly the fields and physical premises of a chosen judgment in
    the joint table. Each family has its own head opcode. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticPositiveClosureSyntax ArithmeticCallSyntax ArithmeticLogicalDeductions ArithmeticEquality.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition types := [ax_sort;ax_var;ax_pi;intro_lam;elim_app;conversion].
Definition heads := [neutral_sort;neutral_var;neutral_pi;neutral_app].
Definition grades := [grade_zero;grade_next].
Local Ltac select_rules := cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program
 EquationProgram.instructions types heads grades map List.app]; repeat first
 [apply done|apply keep|eapply discard;[reflexivity|discriminate|]].
Lemma type_group : plan ArithmeticCheckerProgram.Rule TypingProgram.program (map TypingProgram.clause types).
Proof. select_rules. Qed.
Lemma neutral_group : plan Positive TypingProgram.program (map TypingProgram.clause heads).
Proof. select_rules. Qed.
Lemma grade_group : plan Maximum TypingProgram.program (map TypingProgram.clause grades).
Proof. select_rules. Qed.
Definition family (ks:list instruction) op := forall k, In k ks -> fst (head_row k Var)=op.
Local Ltac membership := intros k H; cbn in H; repeat destruct H as [<-|H]; solve [reflexivity|contradiction].
Lemma type_family : family types ArithmeticCheckerProgram.Rule. Proof. membership. Qed.
Lemma neutral_family : family heads Positive. Proof. membership. Qed.
Lemma grade_family : family grades Maximum. Proof. membership. Qed.
Definition premises J H n (qs:list (opcode*list term)) := forall i o ys,
 nth_error qs i=Some (o,ys) -> derives J (fact H n o ys).
Definition moves G J f := forall A,derives G A -> derives J (rename_formula f A).
Lemma query_at qs i o xs (D:nth_error qs i=Some (o,xs)) :
 nth i (map EquationProgram.request qs) Zero=invoke o xs.
Proof. revert qs D;induction i;intros [|x qs] D;inversion D;subst;try reflexivity;exact (IHi qs D). Qed.
Lemma query_length qs i o xs (D:nth_error qs i=Some (o,xs)) : i<length (map EquationProgram.request qs).
Proof. rewrite length_map;apply nth_error_Some;rewrite D;discriminate. Qed.
Lemma inner k : recursive (TypingProgram.clause k)=map EquationProgram.request (recursive_rows k Var).
Proof. destruct k;reflexivity. Qed.
Lemma outer k : external (TypingProgram.clause k)=map EquationProgram.request (original k Var).
Proof. destruct k;reflexivity. Qed.
Lemma model_ren V R m H f : rename_formula f (TypingProgram.model V R m H)=
 TypingProgram.model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f H).
Proof. unfold TypingProgram.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,
 ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Theorem inspect G V R m H ks op xs Z (plan0:plan op TypingProgram.program (map TypingProgram.clause ks))
 (same:family ks op) (M:derives G (TypingProgram.model V R m H)) (P:derives G (fact H (Succ V) op xs))
 (use:forall k,In k ks -> forall J f a, moves G J f ->
   (forall j,derives J (Eq (nth j (snd (head_row k a)) Zero) (rename_term f (nth j xs Zero)))) ->
   premises J (rename_term f H) (Succ (rename_term f V)) (recursive_rows k a) ->
   premises J (rename_term f R) (rename_term f m) (original k a) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply run; [|eapply (prune _ _ _ plan0);eapply member_instance;
   [exact M|exact (and_left _ _ _ P)|exact (and_right _ _ _ P)]].
 assert (each:forall k,In k ks -> branch (TypingProgram.clause k) G V R m H (Succ V) (invoke op xs) Z).
 { intros k I;unfold branch.
   set (r:=TypingProgram.clause k);set (n:=ArithmeticClauseFormula.local_count (body r)).
   pose (D:=here (ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r R m H (Succ V) (invoke op xs))).
   apply (use k I _ (fun i=>n+i) Var).
   - intros A T;apply under,ArithmeticBoundedQuantifierBlocks.push,T.
   - intro j;eapply (ArithmeticRelativeHornArguments.argument _ r R m H (Succ V) op _ xs j);
     [unfold r,TypingProgram.clause;cbn [body make head]; rewrite (same k I);reflexivity|exact D].
   - intros i o ys E;eapply (ArithmeticRelativeHornArguments.recursive_premise _ r R m H (Succ V) _ i o ys);
     [unfold r;rewrite inner;eapply query_length,E|unfold r;rewrite inner;eapply query_at,E|exact D].
   - intros i o ys E;eapply (ArithmeticRelativeHornArguments.external_premise _ r R m H (Succ V) _ i o ys);
     [unfold r;rewrite outer;eapply query_length,E|unfold r;rewrite outer;eapply query_at,E|exact D]. }
 assert (collect : forall vs, (forall k, In k vs -> branch (TypingProgram.clause k) G V R m H (Succ V) (invoke op xs) Z) ->
    branches (map TypingProgram.clause vs) G V R m H (Succ V) (invoke op xs) Z).
 { induction vs as [|k vs IH];intro get;[exact tt|]. split;[apply get;left;reflexivity|].
   apply IH;intros j I;apply get;right;exact I. }
 exact (collect ks each).
Qed.
Print Assumptions inspect.
