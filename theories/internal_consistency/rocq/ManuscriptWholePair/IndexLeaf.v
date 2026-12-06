(** Original variable lookup reads the measured faithful prefix at the very
    classifier chosen by the caller. The only installed certificate is
    CVar[index code], including when the classifier formation is converted. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptHeightEquality Require Formation.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptSourceTyping Require PhysicalWrites FormationSites VariableLift.
From ManuscriptArithmeticDecoration Require RuleStorage SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticModelCarrier
 ArithmeticCallArguments ArithmeticCallCongruence ArithmeticNaturalFunctionality ArithmeticTermTowerBounds
 ArithmeticFactTransport ArithmeticCallSyntax ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Definition key (s:StructuralCodes.tag) i:=TypingProgram.node s[i].
Lemma price G tag i b (kind:tag=CVar \/ tag=CSort)(paid:le G i b):le G(key tag i)(PhysicalWrites.width b).
Proof.
 pose(code:=key tag(Var 0)).
 pose(env:=fun _ : nat=>i).
 pose proof(ArithmeticTermTowerBounds.expression_bound code G env b(fun _=>paid))as bill.
 unfold code,key,TypingProgram.node in bill;rewrite ArithmeticTypedVariable.unary_subst in bill.
 cbn[codes]in bill;rewrite !ArithmeticCallSyntax.pair_subst in bill.
 change(le G(key tag i)(ArithmeticTermTowerBounds.iterate(ArithmeticTermTowerBounds.height(key tag(Var 0)))b))in bill.
 eapply transitive;[exact bill|]. apply ArithmeticTermTowerBounds.height_monotone;destruct kind as [->| ->];vm_compute;lia.
Qed.
Theorem write:Walk.writer SubjectTags.variable_case.
Proof.
 intros G e c v a b world inputs site calls.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(small:=and_left _ _ _(and_left _ _ _ entry)).
 pose(oldwidth:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(other:=and_right _ _ _ inputs). pose(chosen:=and_left _ _ _ other).
 pose(rest:=and_right _ _ _ other). pose(prefix:=and_left _ _ _ rest).
 pose(bank:=and_left _ _ _(and_right _ _ _ rest)). pose(fees:=and_right _ _ _(and_right _ _ _ rest)).
 pose(caps:=and_right _ _ _ fees). pose(base:=and_left _ _ _ caps).
 pose(Dcap:=and_left _ _ _(and_right _ _ _ caps)). pose(Ecap:=and_left _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(widths:=and_right _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(rawinc:=transitive _ _ _ _ oldwidth(and_left _ _ _ widths)).
 pose(fee:=and_left _ _ _(and_right _ _ _ widths)). pose(sizes:=and_right _ _ _(and_right _ _ _ widths)).
 pose(Wcap:=transitive _ _ _ _ oldwidth(transitive _ _ _ _ (RuleStorage.carrier G(t e 0))base)).
 pose(fields:=SelectedNode.original_judgment site). rewrite SelectedNode.judgment in fields.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ fields)as [dd [cc [ss tt0]]].
 pose(guard:=VariableLift.lookup_inputs _ _ _ _ (SelectedNode.premises site)).
 pose(num:=and_left _ _ _ guard).
 pose(lookup:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ cc(eq_reflexivity _ _)tt0(and_right _ _ _ guard)).
 pose(read:=Contract.read G(t e)(e 1)(t e 20)(t e 21)(v 15)(v 16)(v 17)(v 18)(v 0)(v 1)(v 7)(v 8)
  (a 5)(v 3)(v 9)(v 10)(and_right _ _ _(and_right _ _ _ prefix))lookup(Request.formation _ _ _ _ chosen)).
 pose(code:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 num)Wcap).
 pose(k:=key CVar(a 4)).
 apply(Request.put G v k(transitive _ _ _ _ (price G CVar(a 4)(v 21)(or_introl eq_refl)code)fee)).
 pose(reg:=FormationSites.variable_regs a(v 7)(v 8)(v 9)(v 10)).
 pose(r:=fun i=>match i with 0=>v 6|S i=>reg(S i)end).
 assert(regs:forall i,le G(r i)(v 21)).
 { pose(cf:=and_left _ _ _ chosen). pose(grade:=and_left _ _ _(and_right _ _ _ cf)).
   pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ cf))).
   intros [|[|[|[|[|[|[|i]]]]]]];first[exact Dcap|exact Ecap|exact code|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1(and_left _ _ _ prefix))Wcap)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)Wcap)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tag)base)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 grade)(transitive _ _ _ _ (RuleStorage.carrier _ _)base))|
    destruct i;apply zero]. }
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ rawinc small(and_left _ _ _ bank)num).
 pose(post:=PhysicalWrites.write G(v 21)(v 15)(v 16)(v 17)(v 18)(v 19)(v 20) SubjectTags.variable_case r Zero Zero
  (and_left _ _ _(and_right _ _ _ bank))(and_right _ _ _(and_right _ _ _ bank))
  (transitive _ _ _ _ fee(and_left _ _ _ sizes))(transitive _ _ _ _ fee(and_right _ _ _ sizes))
  regs(zero _ _)(zero _ _)
  (and_intro _ _ _(and_left _ _ _(and_right _ _ _ prefix))(and_intro _ _ _(and_right _ _ _ read)(eq_reflexivity _ _)))
  (and_intro _ _ _ copy(and_intro _ _ _(and_left _ _ _ read)(eq_reflexivity _ _)))(eq_reflexivity _ _)).
 assert(index:derives G(Eq(TypingProgram.var(a 4))(TypingProgram.var(b 3)))).
 { apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(symmetry _ _ _(SelectedNode.params site 2 ltac:(cbn;lia)))]. }
 apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ Rule [v 6;v 7;v 8;k;TypingProgram.var(a 4);v 9;v 10] _);
   [repeat split;first[exact(transitivity _ _ _ _ index(SelectedNode.full site))|apply eq_reflexivity|exact tt]|exact(and_left _ _ _ post)].
 - eapply two_equal;[apply eq_reflexivity|exact(transitivity _ _ _ _ index(SelectedNode.labels site))|exact(and_right _ _ _ post)].
Qed.
Print Assumptions write.
