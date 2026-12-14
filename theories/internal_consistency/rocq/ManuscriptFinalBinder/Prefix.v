(** Pay the extension at the stage of the physical parent. Its telescope
    account and its receiver tables can then be reused at either body port. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Physical Extension Write.
From ManuscriptFinalWalk Require Main Telescope.
From ManuscriptFinalRoot Require ContextRoom.
From ManuscriptFinalSort Require Universe.
From ManuscriptFinalChild Require Bank Receiver.
From ManuscriptWholePair Require Schema Walk Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptFaithfulReceiver Require Schedule.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptDomainChoice Require Domain.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingRows TypingProgram GradeInduction.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality ArithmeticTypedSourceApplicationRules ArithmeticCallArguments.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation dom:=ManuscriptFinalBinder.Physical.domain.
Local Abbreviation rule:=ManuscriptFinalBinder.Physical.rule.
Definition accounts G e (v:env) n D E:=derives G(Telescope.account(t e 0)n D E).
Definition saved G e v d C n D E:=derives G(ManuscriptFinalChild.Bank.prefix(t e)(e 1)d C(Receiver.resident e v n D E)).
Lemma at_depth G W n m D E (p:derives G(Eq n m))(old:derives G(Telescope.account W n D E)):
 derives G(Telescope.account W m D E).
Proof.
 pose(use:=eq_subst G n m(Telescope.account(shift_term W)(Var 0)(shift_term D)(shift_term E))p).
 unfold inst in use;rewrite !Telescope.sub,!ArithmeticEquality.instantiate_shift_term in use;exact(use old).
Qed.

Section Binder.
Context G e c v k a b (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v(rule k)a b)(safe:Main.guard G e v).
Let entry:=Agreement.entry _ _ _ world.
Let src:=and_left _ _ _ req.
Let raw:=and_left _ _ _(and_left _ _ _ entry).
Let node:=ManuscriptFinalBinder.Physical.from_site _ _ _ _ _ _ _ world req site.
Let extguard:=ManuscriptLookupPhysical.Physical.from_guards _ _ _ _
 (Binders.guard _ _ _ _ _(Source.guard node)).
Let number:derives G(fact(t e 21)(Succ(t e 20))Natural[a 0;a 2]):=fst extguard.
Let src_room:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
Let acc:=at_depth _ _ _ _ _ _(ArithmeticEquality.symmetry _ _ _(Write.decoded world req site))(Main.account _ _ _ safe).
Theorem outer : (saved G e v(a 0)(a 1)(a 2)(v 7)(v 8) * accounts G e v(a 2)(v 7)(v 8))%type.
Proof.
 split;[|exact acc]. pose(pre:=and_left _ _ _(and_right _ _ _(and_right _ _ _ req))).
 pose proof(SelectedNode.original_judgment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)as eq;rewrite SelectedNode.judgment in eq.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [d [C _]].
 apply and_intro;[exact number|]. apply and_intro.
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _(ArithmeticEquality.symmetry _ _ _(Write.decoded world req site))
  (eq_reflexivity _ _)(eq_reflexivity _ _)(Write.context_row req)).
 - exact(Extension.prefix_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(ArithmeticEquality.symmetry _ _ _ d)
   (ArithmeticEquality.symmetry _ _ _ C)(and_right _ _ _(and_right _ _ _ pre))).
Qed.
Theorem inner q F j
 (domain:derives G(GradeInduction.typed(v 17)(v 18)(a 2)(v 7)(v 8)q(Extension.full k b)F j)):
 (saved G e v(a 3)(ext(a 1)(a 4))(Succ(a 2))(ext(v 7)(Extension.full k b))(ext(v 8)(Binders.dom_value k a)) *
  accounts G e v(Succ(a 2))(ext(v 7)(Extension.full k b))(ext(v 8)(Binders.dom_value k a)))%type.
Proof.
 pose(sel:=Extension.chosen _ _ _ _ _ _ _ world req site).
 pose(ready:=Domain.ready _ _ _ _ _ _ _ _ _ _ _ sel).
 pose(gr:=and_left _ _ _(and_right _ _ _(and_left _ _ _ sel))).
 pose(occ:=and_left _ _ _(and_right _ _ _ src)).
 pose(top:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry)))).
 pose(cap:=PhysicalOccurrence.below_root _ _ _ _ (Workspace.field _ _ _ _ _ 0 top)
   (Workspace.field _ _ _ _ _ 0(and_left _ _ _ src))occ).
 pose(st:=ContextRoom.stage _ _ _ _ entry cap(and_left _ _ _(Write.funds req))).
 pose(z:=it 128(t e 0)).
 destruct(Telescope.funds _ _ _ _ _ acc(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 number)src_room))as [D E].
 pose(ceil:=Telescope.ceiling_bound G(t e 0)).
 assert(fee:le G(Schedule.fee z)(v 22)).
 { unfold z;rewrite Schedule.levels,<-ArithmeticTermTowerBounds.iterate_add;exact st. }
 pose(rows:=Extension.same_bank _ _ _ _ _ _ _ z q F j world req site(ArithmeticTermTowerBounds.increasing 128 _ _)
   (transitive _ _ _ _ D ceil)(transitive _ _ _ _ E ceil)(transitive _ _ _ _ fee(Main.raw_room _ _ _ safe))
   (transitive _ _ _ _ fee(Write.six_room req))domain).
 split.
 - apply and_intro;[|exact rows]. destruct k;exact(fst(snd(snd(snd(snd extguard))))).
 - apply(Telescope.extend G(t e 0)(a 2)(v 7)(v 8)(dom k b)(Extension.full k b)(Binders.dom_value k a) acc).
   + pose proof(Workspace.pay G(atom GExtend)(fun _=>Zero)(t e 20) ltac:(vm_compute;lia)(fun _=>zero G _)) as tag.
     rewrite TypingRows.atom_sub in tag. eapply transitive;[exact tag|].
     eapply transitive;[|exact(Universe.lower _ _ entry)]. apply ArithmeticTermTowerBounds.height_monotone;lia.
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(Source.domain node))src_room).
   + exact(and_left _ _ _(and_right _ _ _ ready)).
   + exact(Workspace.field _ _ _ _ _ 1 gr).
Qed.
End Binder.
Print Assumptions outer.
Print Assumptions inner.
