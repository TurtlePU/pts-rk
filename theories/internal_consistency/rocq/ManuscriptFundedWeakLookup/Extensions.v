(** The detached prefix extends the destination alone. On the active tape
    the old declaration and its recorded offset extend both telescopes. *)
From ManuscriptFundedWeakLookup Require Import Funds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation ext:=(binary GExtend).

Lemma prefix_at G e p i E A (fund:derives G(Funds.funds e p))(cap:derives G(Le(Succ i)(e 1)))
 (prev:derives G(Imp(State.dest true p i E)(State.mapping p(p 8)E Zero i)))
 (ctx:derives G(State.dest true p(Succ i)(ext E A))):
 derives G(State.mapping p(p 8)(ext E A)Zero(Succ i)).
Proof.
 pose(M:=Funds.compact G e p fund);pose(b:=Funds.bank G e p fund).
 pose(parts:=Funds.children G _ _ (p 6)i E A M ctx).
 pose(sc:=and_right _ _ _ parts);pose(tel:=and_left _ _ _ parts).
 apply(ArithmeticOffsetPrefixLookup.extension G(State.P p)(p 0)(p 1)(p 2)(p 3)(p 6)(p 8) E i A).
 - exact(Funds.lookup_ready _ _ _ fund).
 - exact(transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ b)(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ b)).
 - eapply transitive;[exact cap|]. eapply transitive;[component fund|apply Funds.source_in].
 - component fund.
 - exact(imp_elim _ _ _ prev tel).
 - eapply ArithmeticScopeSerialization.scope_code;[exact M|exact(Funds.dst _ _ _ fund)|component fund|exact sc].
 - exact(Funds.within e p G E A (Workspace.field _ _ _ _ _ 1 tel)(Workspace.field _ _ _ _ _ 1 sc)fund).
Qed.

Lemma prefix:Tape.advance true Funds.given(State.test true).
Proof.
 intros G e p i v x y fund cap link prev;rewrite State.literal in prev|-*.
 apply imp_intro;eapply prefix_at;[apply under,fund|apply under,cap|apply under,prev|apply here].
Qed.

Lemma active_at G e p i v (fund:derives G(Funds.funds e p))
 (same:derives G(Eq(v 4)(p 7)))
 (edge:derives G(CutSpine.act_term false e i(v 4)(v 10)(v 11)))
 (prev:derives G(Imp(State.old p i(v 1))(Imp(State.dest false p i(v 3))(State.mapping p(v 1)(v 3)i(p 7)))))
 (old:derives G(State.old p(Succ i)(ext(v 1)(v 10))))
 (dst:derives G(State.dest false p(Succ i)(ext(v 3)(v 11)))):
 derives G(State.mapping p(ext(v 1)(v 10))(ext(v 3)(v 11))(Succ i)(p 7)).
Proof.
 pose(sm:=Funds.src _ _ _ fund);pose(cm:=Funds.compact _ _ _ fund);pose(rm:=Funds.dst _ _ _ fund).
 pose(b:=Funds.bank _ _ _ fund).
 pose(pr:=Funds.children G _ _ (p 6)i _ _ sm old).
 pose(pt:=Funds.children G _ _ (Add(p 6)(p 7))i _ _ cm dst).
 pose(c:=and_left _ _ _ pt);pose(s:=and_right _ _ _ pt).
 pose(sc:=ArithmeticScopeCarrier.lift_fact G(p 0)(Bank.source(p 0))(p 1)(State.aux p 0) Scope[Add(p 6)i;v 10]
   (reflexive _ _)sm(ArithmeticOffsetSubstitutionSetup.source_model _ _ b)(and_right _ _ _ pr)).
 pose(k:=ArithmeticDigitBounds.extend_left G(p 6)i).
 assert(d:derives G(Le(p 7)(Bank.source(p 0))))by(eapply transitive;[component fund|apply Funds.source_in]).
 pose(action:=Actions.recover G(Funds.config e p)(State.aux p)(Add(p 6)i)i(v 4)(v 10)(v 11)
   b ltac:(component fund)(left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)d)k sc edge).
 eapply(ArithmeticOffsetLookupExtension.from_context G(State.P p)(p 0)(p 1)(p 2)(p 3)(Add(p 6)i)(v 1)(v 3)i(p 7)(v 10)(v 11)).
 - exact(Funds.lookup_ready _ _ _ fund).
 - exact k.
 - exact d.
 - eapply Funds.depth_eq;[apply arithmetic,addition_successor|exact old].
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact same|apply eq_reflexivity|apply eq_reflexivity|exact action].
 - exact(imp_elim _ _ _ (imp_elim _ _ _ prev(and_left _ _ _ pr))c).
 - eapply ArithmeticContextSerialization.context_code;[exact cm|exact rm|component fund|exact c].
 - eapply ArithmeticScopeSerialization.scope_code;[exact cm|exact rm|component fund|exact s].
 - exact(Funds.within e p G _ _ (Workspace.field _ _ _ _ _ 1 c)(Workspace.field _ _ _ _ _ 1 s)fund).
Qed.
Lemma active:Tape.advance false Funds.given(State.test false).
Proof.
 intros G e p i v x y fund cap link prev;rewrite State.literal in prev|-*.
 pose(parts:=and_right _ _ _ link);cbn[ArithmeticClauseInvariant.formulas]in parts.
 pose proof parts as h;do 6 apply and_right in h.
 pose(edge:=and_left _ _ _ h);pose(a:=and_left _ _ _(and_right _ _ _ h)).
 apply and_intro.
 - exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ a)(and_left _ _ _ prev)).
 - apply imp_intro,imp_intro;eapply active_at.
   + apply under,under,fund.
   + apply under,under;exact(and_left _ _ _ prev).
   + apply under,under,edge.
   + apply under,under;exact(and_right _ _ _ prev).
   + apply under,here.
   + apply here.
Qed.
Print Assumptions prefix.
Print Assumptions active.
