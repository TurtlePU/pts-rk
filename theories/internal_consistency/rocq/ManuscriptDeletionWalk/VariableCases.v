(** Keep the exact semantic witness visible to the trace writer. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticFactTransport ArithmeticSubstitutionVariableValues.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require Survivors.
From ManuscriptPassVariableDeletion Require Import Branches Principal.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassDeleted Require DeletedIndex SelectedLookup.
From ManuscriptPassPreservation Require VariableCertificate VariablePremises.
From ManuscriptPassLabels Require PairedVariable.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
From ManuscriptErasureSubstitute Require VariableView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation result e q:=(Branches.pair e q(e 25)(e 26)(e 27)(e 24)).
Local Ltac section_of h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in section_of r].
Lemma kept G e i j idx (site:Branches.site G e)(bump:derives G(ArithmeticIndexBump.bump(e 17)j i))
 (old:derives G(rows e 0 Lookup[e 13;i;e 23]))(g:derives G(lookup(e 29)(e 30)(e 16)j(e 24)))
 (num:derives G(rows e 10 Natural[idx;j]))(fx:derives G(Eq(e 25)(var idx)))(fy:derives G(Eq(e 26)(var idx))):
 derives G(result e(VariablePremises.proof_of idx)).
Proof.
 pose(found:=Survivors.use _ _ _ _ _ _ _ _ _ _(Branches.raw_banks site)(survivors site)bump old(type_sub site)).
 pose(c:=VariableCertificate.construct _ _ _ _ _ _ _ _ _ _ _ _ _(six site)(room site)(Branches.wf site)g num found).
 pose(l:=PairedVariable.mark_variable _ _ _ _ _ (marks site)
 (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 num)(and_left _ _ _(room site)))(mark_room site)).
 apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [e 12;e 14;e 16;VariablePremises.proof_of idx;var idx;e 27;e 24]);[|exact c].
   repeat split;first[apply eq_reflexivity|exact(symmetry _ _ _ fx)|exact tt].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [VariablePremises.proof_of idx;var idx]);[|exact l].
   exact(eq_reflexivity _ _,(symmetry _ _ _ fy,tt)).
Qed.
Lemma removed_at G e (s:Branches.site G e)(num:derives G(rows e 10 Natural[e 22;e 17]))
 (old:derives G(rows e 0 Lookup[e 13;e 17;e 23]))(g:derives G(lookup(e 29)(e 30)(e 15)(e 17)(e 24))):
 derives G(result e(e 28)).
Proof.
 pose(grade:=imp_elim _ _ _(and_left _ _ _(and_right _ _ _(Branches.grade_at _ _ _ s num)))g).
 eapply DeletedIndex.selected;[exact(raw _ _ s)|exact num|exact(SelectedLookup.use _ _ _ _ _ _ _ _ _ (removed s)old)|
   exact(full_sub s)|exact(mark_sub s)|exact(type_sub s)|].
 apply and_intro;[|exact(and_right _ _ _(operand s))].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [e 12;e 14;e 16;e 28;e 18;e 20;e 21]);[|exact(and_left _ _ _(operand s))].
 repeat split;first[apply eq_reflexivity|exact(symmetry _ _ _ grade)|exact tt].
Qed.
Theorem choose G e i Z (s:Branches.site G e)(num:derives G(rows e 10 Natural[e 22;i]))
 (old:derives G(rows e 0 Lookup[e 13;i;e 23]))(grade:derives G(lookup(e 29)(e 30)(e 15)i(e 24)))
 (select:forall J f,moves G J f->derives J(result(act f e)(rn f(e 28)))->derives J(rename_formula f Z))
 (survive:forall J f idx,moves G J f->derives J(Eq(rn f(e 25))(var idx))->
 derives J(result(act f e)(VariablePremises.proof_of idx))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(VariableView.cases G(e 10)(e 11)(e 17)(e 18)(e 22)i(e 25)Z(raw _ _ s)num(full_sub s));
 [intros J f m side|intros J f m eqi|intros J f m idx j eqi side pred].
 all:pose(t:=Principal.move_site _ _ _ _ m s);pose(a:=act f e);
 pose proof(m _ old)as l;unfold rows in l;rewrite fact_rename in l;
 pose proof(m _ grade)as g;unfold lookup in g;rewrite fact_rename in g;
 pose proof(m _ num)as n;unfold rows in n;rewrite fact_rename in n.
 - pose(fx:=ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _(raw _ _ t)n side(full_sub t)).
   apply(survive J f _ m fx);apply(kept J a(rn f i)(rn f i)(a 22)t);[apply or_left,and_intro;[exact side|apply eq_reflexivity]|exact l| |exact n|exact fx|].
   + exact(imp_elim _ _ _(imp_elim _ _ _(and_left _ _ _(Branches.grade_at _ _ _ t n))side)g).
   + exact(ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _(raw _ _ t)n side(mark_sub t)).
 - apply(select J f m);exact(removed_at _ _ t(Principal.number_index _ _ _ _ _ _ eqi n)
   (lookup_index _ _ _ _ _ _ _ eqi l)(Principal.grade_index _ _ _ _ _ _ _ eqi g)).
 - pose(rev:=symmetry _ _ _ eqi);pose(n0:=Principal.number_index _ _ _ _ _ _ rev n).
   pose(fx:=ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ (raw _ _ t)n0 pred side(full_sub t)).
   apply(survive J f idx m fx);apply(kept J a(Succ j)j idx t);
   [apply or_right,and_intro;[exact side|apply eq_reflexivity]|exact(lookup_index _ _ _ _ _ _ _ rev l)| |exact pred|exact fx|].
   + pose(pt:=GradeSplice.use J(a 33)(a 29)(a 30)(a 15)(a 16)(a 17)(a 21)j(a 24)(Branches.grades t)
     (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 pred)(and_left _ _ _(room t)))ltac:(section_of(room t))).
     exact(imp_elim _ _ _(imp_elim _ _ _(and_right _ _ _(and_right _ _ _ pt))side)(Principal.grade_index _ _ _ _ _ _ _ rev g)).
   + exact(ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _(raw _ _ t)n0 pred side(mark_sub t)).
Qed.
