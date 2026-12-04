(** At the deleted index there is no destination lookup. Its old classifier
    is the insertion of the operand classifier at the current cutoff. This
    relation survives a further binder in the same receiving raw table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticShiftCompletion ArithmeticShiftCancellation
  ArithmeticSubstitutionVariableValues ArithmeticModelCarrier ArithmeticFactTransport
  ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassLookup Require BinderLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation ext := TypingProgram.extend.

Theorem newest G B R D A h (M : derives G (raw B R))
  (lookup : derives G (row B R Lookup [ext D A;Zero;h])) :
  derives G (row B R Shift [Zero;A;h]).
Proof. exact (VariableContext.head_type G B R D A h M lookup). Qed.

Theorem lift G B R W T k D C A h A' h'
  (source : derives G (raw B R)) (target : derives G (raw W T))
  (room : derives G (Le (Workspace.price B) W))
  (inner : derives G (row B R Lookup [D;k;h]))
  (outer : derives G (row B R Lookup [ext D C;Succ k;h']))
  (operand_type : derives G (row B R Shift [Zero;A;A']))
  (previous : derives G (row W T Shift [k;A;h])) :
  derives G (row W T Shift [Succ k;A';h']).
Proof.
  pose (inc := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G B) room).
  pose (copy := fun xs => ArithmeticModelCarrier.original_fact G B W R T Shift xs inc source target).
  pose (next := BinderLookup.previous_shift G B R D C k h h' source inner outer).
  apply (ArithmeticShiftCompletion.shift_complete G W T k Zero A h A' h'
    target (zero _ _) previous (copy _ next) (copy _ operand_type)).
  pose (v := fun j => nth j [k; A'; h'] Zero).
  assert (small : Workspace.small G v B).
  { intros [|[|[|j]]]; cbn [v nth];
      first [exact (Workspace.field _ _ _ _ _ 1 inner) |
             exact (Workspace.field _ _ _ _ _ 2 operand_type) |
             exact (Workspace.field _ _ _ _ _ 2 outer) | destruct j; apply zero]. }
  pose proof (Workspace.pay G (invoke Shift [Succ (Var 0);Var 1;Var 2]) v B ltac:(vm_compute;lia) small) as address.
  rewrite ArithmeticCallSyntax.invoke_subst in address.
  exact (transitive _ _ _ _ address room).
Qed.

(** An operand already typed in the shortened context can now serve at the
    deleted index with its exact proof code, including any conversions.
    The three substitution outputs are the actual subject, marks and type. *)
Theorem selected G W R LV LH TV TH n D E k idx q u v A h x y U g
  (raw_model : derives G (raw W R)) (number : derives G (row W R Natural [idx;k]))
  (classifier : derives G (row W R Shift [k;A;h]))
  (subject_sub : derives G (row W R Substitute [k;u;var idx;x]))
  (label_sub : derives G (row W R Substitute [k;v;var idx;y]))
  (type_sub : derives G (row W R Substitute [k;u;h;U]))
  (operand : derives G (CertificateLabels.paired LV LH TV TH n D E q u v A g)) :
  derives G (CertificateLabels.paired LV LH TV TH n D E q x y U g).
Proof.
  pose (fx := ArithmeticSubstitutionVariableValues.selected_value G W R k u idx x raw_model number subject_sub).
  pose (fy := ArithmeticSubstitutionVariableValues.selected_value G W R k v idx y raw_model number label_sub).
  pose (ft := ArithmeticShiftCancellation.cancel G W R k u A h U raw_model classifier type_sub).
  apply and_intro.
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [n;D;E;q;u;A;g]); [|exact (and_left _ _ _ operand)].
    repeat split; first [apply eq_reflexivity | apply symmetry; assumption | exact tt].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [q;v]); [|exact (and_right _ _ _ operand)].
    exact (eq_reflexivity _ _, (symmetry _ _ _ fy, tt)).
Qed.
Print Assumptions lift.
Print Assumptions selected.
