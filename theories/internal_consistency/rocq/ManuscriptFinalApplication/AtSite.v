(** Recover the observation at the exact full operand and the independent
    result formation offered to the bounded whole-source writer. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require Cut.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFullCutCaller Require Caller.
From ManuscriptFullCutApplication Require Replay.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationOffer Require Import Measured.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceTreeViews
 ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation app:=SubjectTags.application_case.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma guard G W R Q O a (old:derives G(model W R(Succ W)))(dst:derives G(model Q O(Succ Q)))
 (room:derives G(Le W Q))(source:derives G(FormationSites.premises W R rule_application a)):
 derives G(FormationSites.premises Q O rule_application a).
Proof.
 unfold FormationSites.premises in *.
 cbv beta iota zeta delta [rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values
  ArithmeticClauseInvariant.formulas map] in source|-*.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in source|-*.
 let rec field h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in field r]in
 repeat first[solve[eapply ArithmeticModelCarrier.original_fact;[exact room|exact old|exact dst|field source]]|
 apply eq_reflexivity|apply and_intro].
Qed.
Section App.
Context {G e c v a b} (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Let entry:=Agreement.entry _ _ _ world.
Let old:=and_left _ _ _(and_left _ _ _ entry).
Let main:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry)).
Let grow:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
Definition large:CaseContext.site G(t e)(e 1)c(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)app a b.
Proof.
 destruct site as [bound root physical full labels judgment tests facts params children tags].
 constructor;try assumption.
 - intros i ok;exact(transitive _ _ _ _ (bound i ok)grow).
 - exact(guard _ _ _ _ _ _ old main grow facts).
 - intros i ok;exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow old main(children i ok)).
Defined.

Theorem selected ds B i
 (next:derives G(row(t e 0)(t e 1)Natural[ds;Succ(a 2)]))
 (family:FormationChoice.selected G(t e)(e 1)ds(binary GExtend(a 1)(a 4))(a 5)B i):
 derives G(Replay.agreement(t e 0)(t e 1)(b 11)B(v 9)i(v 10)).
Proof.
 pose(source:=and_left _ _ _ asked).
 pose(tree:=and_left _ _ _ source). pose(occ:=and_left _ _ _(and_right _ _ _ source)).
 pose(picked:=Request.formation _ _ _ _ (and_left _ _ _(and_right _ _ _ asked))).
 eapply(Cut.from_occurrence G(t e)(e 1)a(b 7)(b 8)(b 11)ds B i(v 9)(v 10)world).
 - exact(Caller.physical large tree).
 - exact(Caller.location large occ).
 - exact(SelectedNode.children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 0 ltac:(cbn;lia)).
 - exact(CaseContext.number _ _ _ _ _ (SelectedNode.premises _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ large)).
 - exact next.
 - exact(Caller.selected_operand large world tree occ).
 - exact family.
 - exact(Caller.result_at_registers large _ _ picked).
Qed.
End App.
Print Assumptions selected.
