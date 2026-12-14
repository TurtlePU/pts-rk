(** Pay original and six-rule addresses at the same visible-field ceiling. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextSerialization ArithmeticScopeSerialization
 ArithmeticSerializationBounds ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticShiftPolynomial ArithmeticPairSquaring.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation ext:=(binary GExtend).

Definition room b W V D E A g:=
 And(Le(ext D A)b)(And(Le(ext E g)b)(And(Le(Workspace.price b)W)(Le(Workspace.price b)V))).
Lemma grade_fields G b W V D E A g (pay:derives G(room b W V D E A g)):
 (le G E b * le G g b)%type.
Proof. split;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|
 exact(and_left _ _ _(and_right _ _ _ pay))|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|
 exact(and_left _ _ _(and_right _ _ _ pay))]. Qed.
Lemma lookup G b W V D E A g i Y (pay:derives G(room b W V D E A g))(idx:le G i b)(image:le G Y b):
 le G(invoke Lookup[ext D A;i;Y])W.
Proof.
 pose(a:=fun j=>nth j[ext D A;i;Y]Zero).
 pose proof(Workspace.pay G(invoke Lookup[Var 0;Var 1;Var 2])a b ltac:(vm_compute;lia)
   ltac:(intros [|[|[|j]]];first[exact(and_left _ _ _ pay)|exact idx|exact image|destruct j;apply zero]))as bill.
 rewrite ArithmeticCallSyntax.invoke_subst in bill.
 exact(transitive _ _ _ _ bill(and_left _ _ _(and_right _ _ _(and_right _ _ _ pay)))).
Qed.
Lemma codes G B R W P n D A (src:derives G(model B R(Succ B)))(dst:derives G(model W P(Succ W)))
 (fee:le G(Workspace.price B)W)(context:derives G(row B R Context[n;D]))(scope:derives G(row B R Scope[n;A])):
 derives G(And(row W P Code[D])(row W P Code[A])).
Proof.
 pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>B)B
  ltac:(vm_compute;lia)(fun _=>reflexive G B))as bound.
 pose(fit:=transitive _ _ _ _ bound fee).
 exact(and_intro _ _ _ (ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ src dst fit context)
  (ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ src dst fit scope)).
Qed.
Lemma shifted G B W P X Y (dst:derives G(model W P(Succ W)))(small:le G X B)
 (step:derives G(row W P Shift[Zero;X;Y])):le G Y(ArithmeticPairSquaring.square B).
Proof. exact(transitive _ _ _ _ (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ dst step)
 (ArithmeticPairSquaring.monotone _ _ _ small)). Qed.
Print Assumptions codes.
Print Assumptions lookup.
