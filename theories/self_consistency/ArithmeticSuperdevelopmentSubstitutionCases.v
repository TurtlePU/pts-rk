(** Elimination for every constructor of the finite one-edge relation. Each
    branch receives its actual bounded local witnesses and recursive facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSuperdevelopmentSubstitutionCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Inductive kind:=Id|Pi|Lam|App|Beta.
Definition clause k:=match k with Id=>ArithmeticContextualBeta.identity|Pi=>binder_rule TPi|Lam=>binder_rule TLam|App=>ArithmeticContextualBeta.apply_rule|Beta=>beta_rule end.
Definition node k:=match k with Pi=>PiNode|Lam=>LamNode|_=>AppNode end.
Definition input k (s:nat->term):=match k with Id=>s 1|_=>binary (tag (node k)) (s 1) (s 2) end.
Definition output k (s:nat->term):=match k with Id=>s 1|Beta=>s 6|_=>binary (tag (node k)) (s 3) (s 4) end.
Definition left k (s:nat->term):=match k with Beta=>binary TLam (s 3) (s 4)|_=>s 3 end.
Definition right k (s:nat->term):=match k with Beta=>s 5|_=>s 4 end.
Definition arity k:=local_count (body (clause k)).
Definition external (p:nat->term) (s:nat->term):=fact (p 2) (p 3) Substitute [Zero;s 5;s 4;s 6].
Definition checked (p:nat->term):=ArithmeticSuperdevelopment.model (p 0) (p 2) (p 3) (p 1).
Lemma checked_rename p f:rename_formula f (checked p)=checked (ren f p).
Proof. apply ArithmeticSuperdevelopment.model_rename. Qed.
Definition raw G k p (s:nat->term):Type:=match k with Id=>unit|_=>
 (derives G (observed p (s 0) (s 1) (left k s)) *
 (derives G (observed p (next (node k) (s 0)) (s 2) (right k s)) *
 match k with Beta=>derives G (external p s)|_=>unit end))%type end.
Definition callback G p n t u Z:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k (s:nat->term),
 (forall i,i<arity k->derives K (Le (s i) (rename_term f (p 0))))->
 derives K (Eq (s 0) (rename_term f n))->derives K (Eq (input k s) (rename_term f t))->derives K (Eq (output k s) (rename_term f u))->
 raw K k (ren f p) s->derives K (rename_formula f Z).
Definition branch_case G k p n t u Z (go:callback G p n t u Z):branch (clause k) G (p 0) (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u) Z.
Proof.
 unfold branch,raise;eapply (go _ (fun i=>arity k+i) (ArithmeticFusedZeroFrameWitnesses.raised (arity k) (p 0) G _) k Var).
 - intros i h;apply under;exact (ArithmeticClauseAssignments.variable_bound (arity k) (p 0) G i h).
 - eapply (argument _ (clause k) (p 2) (p 3) (p 1) (Succ (p 0)) Context [Var 0;input k Var;output k Var] [n;t;u] 0);[destruct k;reflexivity|apply here].
 - eapply (argument _ (clause k) (p 2) (p 3) (p 1) (Succ (p 0)) Context [Var 0;input k Var;output k Var] [n;t;u] 1);[destruct k;reflexivity|apply here].
 - eapply (argument _ (clause k) (p 2) (p 3) (p 1) (Succ (p 0)) Context [Var 0;input k Var;output k Var] [n;t;u] 2);[destruct k;reflexivity|apply here].
 - destruct k;[exact tt| | | |]. all: repeat split;try exact tt.
   all: first [
    eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u) 0);[cbn;lia|reflexivity|apply here]|
    eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u) 1);[cbn;lia|reflexivity|apply here]|
    eapply (external_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u) 0);[cbn;lia|reflexivity|apply here]].
Defined.
Definition invert G p n t u Z (M:derives G (checked p)) (O:derives G (observed p n t u)) (go:callback G p n t u Z):derives G Z.
Proof.
 pose proof (member_instance G ArithmeticSuperdevelopment.rules (p 0) (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u) M (and_left _ _ _ O) (and_right _ _ _ O)) as h.
 eapply (ArithmeticRelativeHornCases.run ArithmeticSuperdevelopment.rules G (p 0) (p 2) (p 3) (p 1) (Succ (p 0)) (query n t u));[|exact h].
 unfold ArithmeticSuperdevelopment.rules;repeat split;try exact tt.
 all: first [eapply (branch_case G Id p n t u Z go)|eapply (branch_case G Pi p n t u Z go)|eapply (branch_case G Lam p n t u Z go)|eapply (branch_case G App p n t u Z go)|eapply (branch_case G Beta p n t u Z go)].
Defined.
End ArithmeticSuperdevelopmentSubstitutionCases.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionCases.invert.
