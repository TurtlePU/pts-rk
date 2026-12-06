(** Price both writes from the transformed prefix Context and declaration
    Scope in a compact raw bank.  The selected full shift may come from any
    other model. Neither its carrier nor the selected proof key enters the fee. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupModelSyntax ArithmeticFusedLookupBound
 ArithmeticFusedLookupIndex ArithmeticShiftHeadRecovery ArithmeticScopePolynomialRecovery ArithmeticModelCarrier
 ArithmeticPairSquaring ArithmeticShiftPolynomial ArithmeticCallSyntax ArithmeticContextInsertionSyntax
 ArithmeticTermTowerBounds ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFaithfulWrites Require Payment Write Grades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation raw W P:=(model W P(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation completion:=ArithmeticContextLookupModelSyntax.completion_limit.
Local Abbreviation cap:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation sq:=ArithmeticPairSquaring.square.

Definition fields B:=it 96 B.
Definition fee B:=Workspace.price(fields B).
Lemma small G B:le G B(fields B).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma extension G B D A (d:le G D B)(a:le G A B):le G(ext D A)(fields B).
Proof.
 pose(env:=fun j:nat=>match j with 0=>D|_=>A end).
 pose proof(ArithmeticTermTowerBounds.expression_bound (ext(Var 0)(Var 1))G env B ltac:(intros [];assumption))as h.
 rewrite ArithmeticContextInsertionSyntax.binary_subst in h;eapply transitive;[exact h|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma raised G B:le G(sq(completion B))(fields B).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(sq(completion(Var 0)))G(fun _=>B)B(fun _=>reflexive G B))as h.
 rewrite ArithmeticPairSquaring.square_subst,ArithmeticContextLookupModelSyntax.completion_limit_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma square_small G B:le G(sq B)(fields B).
Proof.
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound(sq(Var 0))G(fun _=>B)B(fun _=>reflexive G B))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma import_shift G U L W P b X Y (src:derives G(raw U L))(dst:derives G(raw W P))
 (room:le G(Workspace.price b)W)(old:le G X b)(new:le G Y b)(step:derives G(row U L Shift[Zero;X;Y])):
 derives G(row W P Shift[Zero;X;Y]).
Proof.
 pose(env:=fun i:nat=>match i with 0=>X|_=>Y end).
 pose proof(Workspace.pay G(cap(invoke Shift[Zero;Var 0;Var 1]))env b ltac:(vm_compute;lia)
   ltac:(intros [];assumption))as charge.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in charge.
 exact(ArithmeticShiftHeadRecovery.recover _ _ _ _ _ _ _ _ _ src dst(transitive _ _ _ _ charge room)step(reflexive _ _)).
Qed.

Section Receiver.
Variables(G:list formula)(B R W P V K n D E A g:term).
Context(base:derives G(raw B R))(dest:derives G(raw W P))(six:derives G(TypingProgram.model V P(Succ W)K)).
Context(ctx:derives G(row B R Context[n;D]))(scope:derives G(row B R Scope[n;A])).
Context(ge:le G E B)(gg:le G g B)(rw:le G(fee B)W)(sw:le G(fee B)V).
Local Definition dfit:=Workspace.field _ _ _ _ _ 1 ctx.
Local Definition afit:=Workspace.field _ _ _ _ _ 1 scope.
Local Definition bill:=and_intro _ _ _ (extension _ _ _ _ dfit afit)
 (and_intro _ _ _(extension _ _ _ _ ge gg)(and_intro _ _ _ rw sw)).
Local Definition coverage:le G(Workspace.price B)W:=
 transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ (small G B))rw.
Local Definition guards:=Payment.codes G B R W P n D A base dest coverage ctx scope.
Theorem newest U L i Y h (physical:derives G(raw U L))(idx:derives G(Eq i Zero))
 (shift:derives G(row U L Shift[Zero;A;Y]))(grade:derives G(Eq g h)):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i Y h).
Proof.
 pose(y:=transitive _ _ _ _ (Payment.shifted G B U L A Y physical afit shift)(square_small G B)).
 exact(Write.newest _ _ _ _ _ _ _ _ _ _ _ _ _ dest six bill(and_left _ _ _ guards)idx
 (import_shift _ _ _ _ _ _ _ _ physical dest rw(transitive _ _ _ _ afit(small G B))y shift)grade y).
Qed.
Theorem older U L i j X Y l h (physical:derives G(raw U L))(idx:derives G(Eq i(Succ j)))
 (tail:derives G(row W P Lookup[D;j;X]))(grade:derives G(HeadFacts.lookup V K E j l))
 (shift:derives G(row U L Shift[Zero;X;Y]))(rank:derives G(Eq l h)):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i Y h).
Proof.
 pose(grow:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G B)coverage).
 pose(context:=ArithmeticModelCarrier.original_fact G B W R P _ _ grow base dest ctx).
 pose(range:=ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ dest context tail).
 pose(x:=ArithmeticFusedLookupBound.field _ _ _ _ _ _ _ _ _ base dest ctx range tail).
 pose(y:=transitive _ _ _ _ (Payment.shifted G(completion B)U L X Y physical x shift)(raised G B)).
 pose(ge_sz:=transitive _ _ _ _ ge(small G B)).
 pose(limits:=Grades.from_row G V K P(Succ W) E j l six grade).
 pose(moved:=import_shift _ _ _ _ _ _ _ _ physical dest rw
  (transitive _ _ _ _ x(transitive _ _ _ _(ArithmeticPairSquaring.lower _ _)(raised G B)))y shift).
 exact(Write.older _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dest six bill(and_right _ _ _ guards)
  idx tail grade moved rank
  (left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ idx)(transitive _ _ _ _(and_left _ _ _ limits)ge_sz))
  y(left_equality _ _ _ _ rank(transitive _ _ _ _(and_right _ _ _ limits)ge_sz))).
Qed.
End Receiver.
Print Assumptions newest.
Print Assumptions older.
