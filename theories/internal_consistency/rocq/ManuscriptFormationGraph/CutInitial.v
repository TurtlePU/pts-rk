(** Replace the special application entry by the same syntax tape used
    under a binder. Its root contains the actual family substitution. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutCodomain CutBinder RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticScopeSerialization
 ArithmeticSerializationBounds ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax
 ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Definition registers (e:env) y : env := fun i=>nth i
 [e 15;ext(e 13)(e 14);e 12;e 13;e 16;Zero;Zero;Zero;Zero;Zero;Zero;Zero;Zero;
  e 17;U(e 18);Zero;y;U(e 18);Zero] Zero.
Local Abbreviation tape e := (CutBinder.fresh_tape e (CutSpine.cut_base e)).
Theorem start G e y n g
 (old : derives G (model (e 1) (e 2) (Succ(e 1))))
 (dest : derives G (model (e 5) (e 6) (Succ(e 5))))
 (bound : derives G (Le (e 1) (e 5)))
 (serial : derives G (Le (ArithmeticSerializationBounds.limit(e 1)) (e 5)))
 (space : derives G (Le (invoke Substitute [Zero;e 16;U(e 18);U(e 18)]) (e 5)))
 (base : derives G (Le (CutSpine.cut_base e) (CutSpine.word e)))
 (rank : derives G (row (e 1) (e 2) Natural [e 18;g]))
 (scope : derives G (row (e 1) (e 2) Scope [n;e 16]))
 (sub : derives G (row (e 1) (e 2) Substitute [Zero;e 16;e 17;y])) :
 derives G (CutFrames.layout true e (registers e y) (tape e)
  (CutCodomain.old e) (CutCodomain.dest e y) (CutCodomain.context e)).
Proof.
 pose (num := ArithmeticModelCarrier.original_fact G (e 1) (e 5) (e 2) (e 6) Natural [e 18;g] bound old dest rank).
 pose (body := ArithmeticModelCarrier.original_fact G (e 1) (e 5) (e 2) (e 6) Substitute [Zero;e 16;e 17;y] bound old dest sub).
 pose (code := ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ old dest serial scope).
 pose (sort := ArithmeticSubstitutionConstructors.copy G false (e 5) (e 6) Zero (e 16) (e 18) g
   dest code num (eq_reflexivity _ _) space).
 apply and_intro.
 - apply and_intro;[apply eq_reflexivity|exact (CutSpine.begin_path _ true e _ base)].
 - apply or_right,or_left. repeat first [exact body|exact sort|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions start.

Definition inputs (e:env) : env := fun i=>nth i [e 15;e 13;e 14;e 12;e 16;e 18;e 1] Zero.

Theorem from_rows G e y n g q p
 (old : derives G (model (e 1) (e 2) (Succ(e 1))))
 (dest : derives G (model (e 5) (e 6) (Succ(e 5))))
 (small : derives G (Le (e 1) (e 7))) (room : derives G (Le (Workspace.price (e 7)) (e 5)))
 (rank : derives G (row (e 1) (e 2) Natural [e 18;g]))
 (scope : derives G (row (e 1) (e 2) Scope [n;e 16]))
 (operand : derives G (row (e 1) (e 2) Tree [q;tj (e 12) (e 13) (e 16) (e 14)]))
 (family : derives G (row (e 1) (e 2) Tree [p;CutCodomain.old e]))
 (sub : derives G (row (e 1) (e 2) Substitute [Zero;e 16;e 17;y])) :
 derives G (CutFrames.layout true e (registers e y) (tape e)
  (CutCodomain.old e) (CutCodomain.dest e y) (CutCodomain.context e)).
Proof.
 pose (arg := CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose (body := CutCodomain.label_fields _ _ _ _ _ _ _ _ family).
 assert (paid : Workspace.small G (inputs e) (e 7)).
 { intros [|[|[|[|[|[|[|i]]]]]]];unfold inputs;cbn [nth];try (destruct i;apply zero).
   all:try exact small.
   all:eapply transitive;[|exact small].
   all:first [exact (fst(fst body))|exact (snd(fst arg))|exact (snd arg)|exact (fst(fst arg))|
     exact (Workspace.field _ _ _ _ _ 1 scope)|exact (Workspace.field _ _ _ _ _ 0 rank)]. }
 eapply (start G e y n g old dest);try assumption.
 - exact (transitive _ _ _ _ small (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (e 7)) room)).
 - eapply transitive;[|exact room].
   pose (b:=Workspace.pay G (ArithmeticSerializationBounds.limit(Var 6))(inputs e) _ ltac:(vm_compute;lia) paid).
   rewrite ArithmeticSerializationBounds.limit_subst in b;exact b.
 - eapply transitive;[|exact room].
   pose (b:=Workspace.pay G (invoke Substitute [Zero;Var 4;U(Var 5);U(Var 5)])(inputs e) _ ltac:(vm_compute;lia) paid).
   rewrite ArithmeticCallSyntax.invoke_subst in b;cbn [map] in b;rewrite ArithmeticTypedVariable.unary_subst in b;exact b.
 - pose (b:=Workspace.pay G (CutSpine.state (Var 0)(ext(Var 1)(Var 2))(Var 3)(Var 1)(Var 4))(inputs e) _ ltac:(vm_compute;lia) paid).
   unfold CutSpine.state in b;rewrite RuleGraph.list_sub in b;cbn [map] in b;rewrite ArithmeticContextInsertionSyntax.binary_subst in b;exact b.
Qed.
Print Assumptions from_rows.

Theorem opened G e y n g q p
 (old : derives G (model (e 1) (e 2) (Succ(e 1))))
 (dest : derives G (model (e 5) (e 6) (Succ(e 5))))
 (small : derives G (Le (e 1) (e 7))) (room : derives G (Le (Workspace.price (e 7)) (e 5)))
 (table : derives G (Le (e 5) (e 0)))
 (rank : derives G (row (e 1) (e 2) Natural [e 18;g]))
 (scope : derives G (row (e 1) (e 2) Scope [n;e 16]))
 (operand : derives G (row (e 1) (e 2) Tree [q;tj (e 12) (e 13) (e 16) (e 14)]))
 (family : derives G (row (e 1) (e 2) Tree [p;CutCodomain.old e]))
 (sub : derives G (row (e 1) (e 2) Substitute [Zero;e 16;e 17;y])) :
 derives G (RoundLogic.call (CutFrames.opened true)
   [tape e;CutCodomain.old e;CutCodomain.dest e y;CutCodomain.context e] e).
Proof.
 pose (layout := from_rows G e y n g q p old dest small room rank scope operand family sub).
 pose (arg := CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose (body := CutCodomain.label_fields _ _ _ _ _ _ _ _ family).
 pose (within := transitive _ _ _ _ small (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (e 7))
   (transitive _ _ _ _ room table))).
 unfold RoundLogic.call at 1;unfold CutFrames.opened;rewrite RoundLogic.locals_sub.
 change (derives G (RoundLogic.locals 19 (e 0) (CutFrames.template true)
   [tape e;CutCodomain.old e;CutCodomain.dest e y;CutCodomain.context e] e)).
 eapply (RoundLogic.introduce G 19 _ _ _ _ (registers e y)).
 - intros i idx;eapply transitive;[|exact within].
   do 19 (destruct i as [|i];[unfold registers;cbn [nth];first
     [apply zero|exact(fst(fst body))|exact(snd(fst body))|exact(fst(fst arg))|exact(snd(fst arg))|
      exact(Workspace.field _ _ _ _ _ 1 scope)|exact(Workspace.field _ _ _ _ _ 2 sub)|
      exact(Workspace.field _ _ _ _ _ 3 sub)|exact(snd body)]|]);lia.
 - rewrite CutFrames.packet;exact layout.
Qed.
Print Assumptions opened.
