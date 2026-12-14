(** Install the receiver at the actual depth and context of the entering
    declaration. The physical caller supplies its original Natural row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulReceiver Require Schedule Prefix.
From ManuscriptFaithfulWrites Require Declaration Context.
From ManuscriptFaithfulBinderWrites Require Trace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptCompactContext Require Support.
From ManuscriptProbeTelescope Require TypedContext.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation ext:=(binary GExtend).

Section Binder.
Context G z t tags d C T n W P V K D E A g (world:Agreement.trace G t tags)
 (enter:FormationChoice.selected G t tags d C T A g)
 (depth:derives G(row(t 20)(t 21)Natural[d;n]))
 (dst:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (trace_fit:le G(t 0)z)(types:le G D z)(grades:le G E z)
 (rw:le G(Schedule.fee z)W)(sw:le G(Schedule.fee z)V).
Let decl_number:=Trace.number _ _ _ world _ _ depth.
Let formed:=FormationChoice.formed _ _ _ _ _ _ _ _ enter.
Local Definition full_size:le G A(Storage.ceiling(t 0)):=
 Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ formed))).
Local Definition grade_size:le G g(t 0):=Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ formed)).
Local Definition nfit:le G n z:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 decl_number)trace_fit.

Theorem from_code (code:derives G(row W P Code[D])):Site.receiver G t W P V K D E A g(Schedule.board z).
Proof.
 pose(base:=Schedule.raw _ _ _ trace_fit).
 pose(tag:=transitive _ _ _ _(Schedule.tag _ _ _ trace_fit)(Schedule.widen G z)).
 assert(domain:derives G(row W P Code[A])).
 { eapply(Declaration.code G t tags d C T A g n W P(Trace.raw _ _ _ world)
   (Agreement.tagger _ _ _ world)dst decl_number enter).
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact trace_fit|].
   exact(Schedule.below G z W Declaration.levels rw ltac:(vm_compute;lia)). }
 exact(Site.Receiver _ _ _ _ _ _ _ _ _ _ _ dst six
  (transitive _ _ _ _ base(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G _)rw))tag base
  (Schedule.addresses _ _ _ _ _ _ _ _ _ trace_fit types grades full_size grade_size rw sw)code domain).
Qed.

Theorem from_context B R (src:derives G(model B R(Succ B)))(ctx:derives G(row B R Context[n;D])):
 Site.receiver G t W P V K D E A g(Schedule.board z).
Proof. exact(from_code(Prefix.code _ _ _ _ _ _ _ _ src dst nfit types rw ctx)). Qed.

Theorem from_prefix U R S H (source:derives G(model U R(Succ U)))(donor:derives G(TypingProgram.model S R(Succ U)H))
 (prefix:derives G(VariablePremises.wf S H n D E)):
 Site.receiver G t W P V K D E A g(Schedule.board z).
Proof. exact(from_code(Prefix.from_wf _ _ _ _ _ _ _ _ _ _ _ _ _ source donor dst six nfit types grades rw sw prefix)). Qed.

Theorem with_children U R S H q F j (source:derives G(model U R(Succ U)))(donor:derives G(TypingProgram.model S R(Succ U)H))
 (typing:derives G(GradeInduction.typed S H n D E q A F j)):
 (Site.receiver G t W P V K D E A g(Schedule.board z) *
 derives G(VariablePremises.wf V K(Succ n)(ext D A)(ext E g)))%type.
Proof.
 split.
 - exact(from_prefix U R S H source donor(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ donor typing)).
 - set(b:=it 64 z).
   assert(raw_room:le G(Support.width b)W)by
    (change(le G(it 320(it 64 z))W);rewrite <-ArithmeticTermTowerBounds.iterate_add;exact rw).
   assert(six_room:le G(Support.width b)V)by
    (change(le G(it 320(it 64 z))V);rewrite <-ArithmeticTermTowerBounds.iterate_add;exact sw).
   pose(grow:=ArithmeticTermTowerBounds.increasing 64 G z).
   assert(fit:ManuscriptFaithfulWrites.Context.fits G b n D E A g).
   { intros [|[|[|[|[|i]]]]];first[exact(transitive _ _ _ _ nfit grow)|exact(transitive _ _ _ _ types grow)|
     exact(transitive _ _ _ _ grades grow)|exact(transitive _ _ _ _ full_size(Schedule.tag G z(t 0)trace_fit))|
     exact(transitive _ _ _ _ grade_size(transitive _ _ _ _ trace_fit grow))|destruct i;apply zero]. }
   exact(ManuscriptFaithfulWrites.Context.from_typing G b t tags d C T A g W P V K n D E U R S H q F j
    (Trace.raw _ _ _ world)source donor dst six raw_room six_room fit typing enter).
Qed.
End Binder.
Print Assumptions from_context.
Print Assumptions from_prefix.
Print Assumptions with_children.
