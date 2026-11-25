(** The original five typings expose the data needed to grade normal syntax.
    Every premise is retrieved from the literal least typing relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticRankStampTypingView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation TYP:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation SL:=ArithmeticNormalizedProgram.slot.
Local Abbreviation call:=ArithmeticNormalizedProgram.query.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation Ext:=(binary GExtend).
Inductive kind:=Universe|VarLeaf|Product|Abstraction|Application.
Definition rule k:=match k with Universe=>ArithmeticNormalizedProgram.typing_sort|VarLeaf=>ArithmeticNormalizedProgram.typing_variable|
 Product=>ArithmeticNormalizedProgram.typing_product|Abstraction=>ArithmeticNormalizedProgram.typing_lambda|Application=>ArithmeticNormalizedProgram.typing_application end.
Definition subject k (s:nat->term):=match k with Universe=>Sort (s 2)|VarLeaf=>unary TVar (s 2)|Product=>Pi (s 2) (s 3)|
 Abstraction=>Lam (s 2) (s 3)|Application=>App (s 2) (s 3) end.
Definition classifier k (s:nat->term):=match k with Universe=>Sort (nc 0)|VarLeaf=>s 4|Product=>Sort (s 10)|
 Abstraction=>Pi (s 4) (s 5)|Application=>s 6 end.
Definition premises G P k (s:nat->term):Type:=let n:=s 0 in let D:=s 1 in
 match k with Universe=>unit|VarLeaf=>derives G (number P (s 2) (s 3))
 |Product=>(derives G (typing P n D (s 2) (Sort (s 6))) * derives G (typing P (Succ n) (Ext D (s 4)) (s 3) (Sort (s 8))) *
   derives G (number P (s 6) (s 7)) * derives G (read P n (s 2) (s 5) (s 4)))%type
 |Abstraction=>(derives G (typing P n D (s 2) (Sort (s 7))) * derives G (read P n (s 2) (s 6) (s 4)) *
   derives G (sorted P n D (s 4) (s 7) (s 8)) * derives G (sorted P (Succ n) (Ext D (s 4)) (s 5) (s 9) (s 10)) *
   derives G (typing P (Succ n) (Ext D (s 4)) (s 3) (s 5)))%type
 |Application=>(derives G (typing P n D (s 2) (Pi (s 4) (s 5))) * derives G (typing P n D (s 3) (s 4)) *
   derives G (sorted P n D (s 4) (s 9) (s 10)) * derives G (sorted P (Succ n) (Ext D (s 4)) (s 5) (s 11) (s 12)) *
   derives G (normal P n (s 6)) * derives G (sorted P n D (s 6) (s 11) (s 12)))%type end.
Definition callback G P n D t T X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k s,
 derives K (Eq (s 0) (rename_term f n))->derives K (Eq (s 1) (rename_term f D))->derives K (Eq (subject k s) (rename_term f t))->
 derives K (Eq (classifier k s) (rename_term f T))->premises K (rename_parameters f P) k s->derives K (rename_formula f X).
Definition handle G P n D t T X k (cb:callback G P n D t T X):
 branch (rule k) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
  (call TYP [n;D;t;T]) X.
Proof.
 set (r:=rule k);set (cnt:=local_count (body r));set (p:=syntax_table P);set (d:=Succ (syntax_bound P));
 set (q:=normal_table P);set (b:=Succ (normal_bound P));set (xs:=[n;D;t;T]).
 unfold branch,raise;eapply (cb _ (fun i=>cnt+i) (ArithmeticFusedZeroFrameWitnesses.raised cnt (normal_bound P) G _) k Var).
 - eapply (argument _ r p d q b (SL TYP) [Var 0;Var 1;subject k Var;classifier k Var] xs 0);[destruct k;reflexivity|apply here].
 - eapply (argument _ r p d q b (SL TYP) [Var 0;Var 1;subject k Var;classifier k Var] xs 1);[destruct k;reflexivity|apply here].
 - eapply (argument _ r p d q b (SL TYP) [Var 0;Var 1;subject k Var;classifier k Var] xs 2);[destruct k;reflexivity|apply here].
 - eapply (argument _ r p d q b (SL TYP) [Var 0;Var 1;subject k Var;classifier k Var] xs 3);[destruct k;reflexivity|apply here].
 - destruct k;cbv beta iota zeta delta [premises];try exact tt.
   all: repeat match goal with |-prod _ _=>split end.
   all: try match goal with |-derives _ (sorted _ _ _ _ _ _)=>apply and_intro end.
   all: match goal with
   | |-derives _ (typing _ ?n ?C ?u ?V)=>
     let rec get i:=first [eapply (recursive_premise _ r p d q b (call TYP xs) i (SL TYP) [n;C;u;V]);[cbn;lia|reflexivity|apply here]|
       lazymatch i with S ?j=>get j end] in get 5
   | |-derives _ (number _ ?a ?i)=>
     let rec get j:=first [eapply (external_premise _ r p d q b (call TYP xs) j Natural [a;i]);[cbn;lia|reflexivity|apply here]|
       lazymatch j with S ?z=>get z end] in get 1
   | |-derives _ (read _ ?n ?x ?w ?u)=>eapply (recursive_premise _ r p d q b (call TYP xs) 1 (SL ArithmeticNormalizedProgram.ReadN) [n;x;w;u]);[cbn;lia|reflexivity|apply here]
   | |-derives _ (normal _ ?n ?u)=>eapply (recursive_premise _ r p d q b (call TYP xs) 6 (SL ArithmeticNormalizedProgram.Normal) [n;u]);[cbn;lia|reflexivity|apply here]
   end.
Qed.
Theorem invert G P n D t T X (M:derives G (conditions P)) (H:derives G (typing P n D t T))
 (cb:callback G P n D t T X):derives G X.
Proof.
 eapply (ArithmeticNormalizedFacts.cases _ TYP);[|exact (normal_model G P M)|exact H].
 split;[exact (handle G P n D t T X Universe cb)|split;[exact (handle G P n D t T X VarLeaf cb)|
 split;[exact (handle G P n D t T X Product cb)|split;[exact (handle G P n D t T X Abstraction cb)|
 split;[exact (handle G P n D t T X Application cb)|exact tt]]]]].
Qed.
End ArithmeticRankStampTypingView.
Print Assumptions ArithmeticRankStampTypingView.invert.
