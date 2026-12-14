(** Collect independent bounded worker results once, retaining both each
    count's budget and its actual graph fact for the recursive constructors. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticQuantifierBlocks ArithmeticCallSyntax ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts
 ArithmeticWorkerWorkBudget ArithmeticWorkerWorkSyntax.
Module ArithmeticWorkerWorkWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts
 ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax.

Record request:=Request { carrier:term;target:term;table:term;operation:ArithmeticWorkerWorkProgram.operation;arguments:list term }.
Definition value q w:=And (Le w (budget (phase (operation q) (carrier q) (arguments q))))
 (fact (table q) (Succ (target q)) (operation q) (arguments q) w).
Definition map_request f q:=Request (f (carrier q)) (f (target q)) (f (table q)) (operation q) (map f (arguments q)).
Definition body q:=value (map_request shift_term q) (Var 0).
Definition available q:=result (carrier q) (target q) (table q) (operation q) (arguments q).
Lemma result_exact q : available q=Ex (body q).
Proof. unfold available,result,BEx,body,value,map_request;cbn [carrier target table operation arguments].
 unfold shift_term at 1;rewrite budget_rename,phase_rename;reflexivity. Qed.
Lemma value_rename q w f : rename_formula f (value q w)=value (map_request (rename_term f) q) (rename_term f w).
Proof. unfold value,map_request;cbn [rename_formula];rewrite budget_rename,phase_rename,fact_rename;reflexivity. Qed.
Definition with_tail G A D (HA:derives G (Ex A)) (HD:derives (map shift_formula G) D) : derives G (Ex (And A D)).
Proof. eapply ex_elim;[exact HA|];apply fresh_exists,and_intro;[apply here|apply under;exact HD]. Defined.
Fixpoint telescope qs:=match qs with []=>Eq Zero Zero|q::tail=>Ex (And (body q) (telescope tail)) end.
Fixpoint available_list qs G : Type:=match qs with []=>unit|q::tail=>(derives G (available q)*available_list tail (map shift_formula G))%type end.
Definition construct qs : forall G,available_list qs G->derives G (telescope qs).
Proof.
 induction qs as [|q qs IH];intros G HS;[apply eq_reflexivity|].
 apply with_tail;[rewrite <-(result_exact q);exact (fst HS)|apply IH;exact (snd HS)].
Defined.
Fixpoint context qs G:=match qs with []=>G|q::tail=>context tail (And (body q) (telescope tail)::map shift_formula G) end.
Definition push qs : forall G A,derives G A->derives (context qs G) (raise (length qs) A).
Proof.
 induction qs as [|q qs IH];intros G A H;cbn [context length];[rewrite raise_zero;exact H|].
 rewrite <-raise_next;apply IH,under;exact (renaming _ _ Datatypes.S H).
Defined.
Fixpoint certificates qs:=match qs with []=>Eq Zero Zero|q::tail=>And (raise (length tail) (body q)) (certificates tail) end.
Definition certify qs : forall G,derives (context qs G) (certificates qs).
Proof. induction qs;intro G;cbn [context certificates];[apply eq_reflexivity|].
 apply and_intro;[apply push;eapply and_left;apply here|apply IHqs]. Defined.
Definition eliminate qs : forall G A,derives (context qs G) (raise (length qs) A)->derives G (telescope qs)->derives G A.
Proof.
 induction qs as [|q qs IH];intros G A H HT;cbn [context length telescope] in *.
 - rewrite raise_zero in H;exact H.
 - eapply ex_elim;[exact HT|];eapply IH;[rewrite raise_next;exact H|eapply and_right;apply here].
Defined.
Definition use G qs A (HS:available_list qs G)
 (H:derives (certificates qs::context qs G) (raise (length qs) A)) : derives G A.
Proof. eapply eliminate;[|apply construct;exact HS].
 exact (imp_elim _ _ _ (imp_intro _ _ _ H) (certify qs G)). Defined.
End ArithmeticWorkerWorkWitnesses.
