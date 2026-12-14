(** Recursive selection on a physical typing child in the strengthened walk.
    The receiver is shared with the parent for both kinds of telescope. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChildStrong Require Funding Read.
From ManuscriptFinalWalk Require Telescope Main.
From ManuscriptFinalChild Require Bank Receiver Prepare Select Endpoint.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem at_prefix G e c v k a b i j x l d C s T n D E Z (edge:Children.port k i j x l)
 (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v k a b)(guard:Main.guard G e v)(calls:Main.children G e k a b)
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 (prefix:derives G(ManuscriptFinalChild.Bank.prefix(t e)(e 1)d C(Receiver.resident e v n D E)))
 (active:derives G(Telescope.account(t e 0)n D E))
 (use:Read.use G e v(SelectedNode.subtree k b i)d C T n D E(b x)(b l)Z):derives G Z.
Proof.
 eapply(Select.open_port G e c v k a b i j x l d C s T 512 Z edge ltac:(vm_compute;lia) world site asked judgment).
 intros J f m z u;cbv zeta;intros digit low high choice.
 pose(r:=Receiver.resident(act f e)(act f v)(rn f n)(rn f D)(rn f E)).
 pose(w:=Endpoint.child f d C s T(b x)(b l)u r z).
 pose(g:=Main.move _ _ _ _ _ m guard).
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req.
 pose proof(m _ active)as ok;rewrite Telescope.moved in ok.
 pose(smaller:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 J z)high).
 pose(bank:=Funding.from_account J(act f e)(rn f c)(act f v)(rn f d)(rn f C)(rn f n)(rn f D)(rn f E)z
   (Schema.move _ _ _ _ m world)req(Main.tables _ _ _ g)(Endpoint.prefix_move _ _ _ _ _ _ _ _ _ _ m prefix)ok low smaller).
 destruct(Prepare.from_rows G e c v k a b i j x l d C s T edge world site asked judgment J f m z u r digit choice bank)
   as [fits label query].
 assert(funded:Main.guard J(act f e)w).
 { constructor;[exact ok|exact(transitive _ _ _ _ smaller(Main.raw_room _ _ _ g))|].
   intros index range;do 15(destruct index as [|index];[lia|]).
   do 6 (destruct index as [|index];[apply(Main.tables _ _ _ g);lia|]);lia. }
 pose(tag:=and_right _ _ _(and_right _ _ _(and_left _ _ _ query))).
 pose(result:=calls J f m i ltac:(destruct edge;cbn;lia)w fits label tag(and_right _ _ _ query)funded).
 eapply(Read.capture _ _ _ _ _ _ _ _ _ _ _ _ Z use J f m z u w digit high choice result eq_refl).
 intros g' q;unfold Request.pair,Read.pair,w,Endpoint.child,ManuscriptFinalChild.Bank.layout,r,Receiver.resident,act;
 cbn[nth];rewrite !ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Theorem same_depth G e c v k a b i j x l s T Z (edge:Children.port k i j x l)
 (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v k a b)(guard:Main.guard G e v)(calls:Main.children G e k a b)
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj(v 0)(v 1)s T)))
 (use:Read.use G e v(SelectedNode.subtree k b i)(v 0)(v 1)T(v 6)(v 7)(v 8)(b x)(b l)Z):derives G Z.
Proof.
 exact(at_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge world asked site guard calls judgment
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ asked)))(Main.account _ _ _ guard)use).
Qed.
Print Assumptions at_prefix.
Print Assumptions same_depth.
