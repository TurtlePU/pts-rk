(** The three lookup relations and the actual receiving context advance
    together. The operand classifier carries its original zero-cut shift. *)
From ManuscriptPassTelescope Require Import SurvivorLift.
From ManuscriptPassVariableDeletion Require SelectedBank.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Definition context (e:env) TV TH b n k C D E F u A g :=
  And (mapped e k C D u) (And (SelectedLookup.invariant (e 0) (e 1) (e 10) (e 11) k C A)
  (And (GradeSplice.mapped b TV TH E F k g) (VariablePremises.wf TV TH n D F))).
Theorem initial G e TV TH b n D E u A g (bank:banks G e)
  (six:derives G (TypingProgram.model TV (e 11) (Succ (e 10)) TH)) (wf:derives G (VariablePremises.wf TV TH n D E)) :
  derives G (context e TV TH b n Zero (ext D A) D (ext E g) E u A g).
Proof.
  apply and_intro;[exact (Survivors.initial _ _ _ _ _ bank)|apply and_intro].
  - exact (SelectedLookup.initial _ _ _ _ _ _ _ (model_at bank 0 ltac:(simpl;auto))
      (model_at bank 10 ltac:(simpl;tauto)) (transitive _ _ _ _ (sz _ _ bank) (zw _ _ bank))).
  - apply and_intro;[exact (GradeSplice.initial _ _ _ _ _ _ _ _ six)|exact wf].
Qed.
Local Definition regs n D F A tag g y i:=nth i [n;D;F;A;tag;g;y] Zero.

Theorem extend G e TV TH b n k C D E F u u' A A' g X X' tag j y
  (bank:banks G e) (site:SurvivorStep.site G e n k C D u u' X X')
  (old:derives G (context e TV TH b n k C D E F u A g))
  (six:derives G (TypingProgram.model TV (e 11) (Succ (e 10)) TH))
  (type_shift:derives G (rows e 8 Shift [Zero;A;A']))
  (decl:derives G (fact TH (Succ TV) Code [n;X';y])) (num:derives G (rows e 10 Natural [tag;j]))
  (sm:Workspace.small G (regs n D F X' tag j y) b) (room:derives G (Le (Workspace.price b) TV)) :
  derives G (context e TV TH b (Succ n) (Succ k) (ext C X) (ext D X') (ext E j) (ext F j) u' A' g).
Proof.
  pose (tail:=and_right _ _ _ old). pose (rest:=and_right _ _ _ tail).
  apply and_intro;[exact (SurvivorLift.extend _ _ _ _ _ _ _ _ _ _ bank site (and_left _ _ _ old))|apply and_intro].
  - exact (SelectedBank.extend _ _ _ _ _ _ _ bank (and_left _ _ _ tail) type_shift).
  - apply and_intro.
    + eapply GradeSplice.lift;[exact six|apply and_intro;[exact (sm 2)|apply and_intro;[exact (sm 5)|exact room]]|
        exact (and_left _ _ _ rest)].
    + eapply (TypingRows.install _ TV (e 11) (Succ (e 10)) TH ctx_cons (regs n D F X' tag j y) six).
      * intros i _;exact (transitive _ _ _ _ (sm i) (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _) room)).
      * apply and_intro;[exact (and_right _ _ _ rest)|apply and_intro;[exact decl|apply eq_reflexivity]].
      * apply and_intro;[exact num|apply eq_reflexivity].
      * apply eq_reflexivity.
      * pose proof (Workspace.pay G (invoke Children [Succ (Var 0);ext (Var 1) (Var 3);ext (Var 2) (Var 5)])
          _ b ltac:(vm_compute;lia) sm) as charge.
        rewrite ArithmeticCallSyntax.invoke_subst in charge;cbn [map] in charge;unfold ext in charge;
        rewrite !ArithmeticContextInsertionSyntax.binary_subst in charge;exact (transitive _ _ _ _ charge room).
Qed.
Print Assumptions initial.
Print Assumptions extend.
