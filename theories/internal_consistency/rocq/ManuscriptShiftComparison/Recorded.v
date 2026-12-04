(** The independent and reconstructed proofs are original arithmetic Tree rows.
    Their proof keys need not agree.  Generate their decorations only at the
    destination, where the trace compares two proofs of the same subject. *)
From Stdlib Require Import List.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets RuleStorage SubjectTags Storage.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptComparisonCases Require MeasuredPair.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Record measured G (e:env) d C s T : Type := ProofRow {
 key:term; height:term;
 tree:derives G(row(e 0)(e 1)Tree[key;tj d C s T]);
 depth:derives G(Depth.tree(e 18)(e 19)key height);
 paid:derives G(Le height(e 8))
}.
Arguments key {_ _ _ _ _ _} _.
Arguments height {_ _ _ _ _ _} _.
Arguments tree {_ _ _ _ _ _} _.
Arguments depth {_ _ _ _ _ _} _.
Arguments paid {_ _ _ _ _ _} _.
Definition resources G e tags (tr:Agreement.trace G e tags) :=
 and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ tr)).
Definition move G J f e d C s T (m:mv G J f)(a:measured G e d C s T):
 measured J(act f e)(rn f d)(rn f C)(rn f s)(rn f T).
Proof.
 refine(ProofRow _ _ _ _ _ _ (rn f(key a))(rn f(height a))
   (MeasuredPair.original_move _ _ _ _ _ _ _ _ _ m (tree a)) _ (m _ (paid a))).
 pose proof(m _ (depth a))as v;unfold Depth.tree in v;rewrite DepthView.row_ren in v;exact v.
Defined.
Lemma trace_move G J f e tags (m:mv G J f)(tr:Agreement.trace G e tags):
 Agreement.trace J(act f e)(rn f tags).
Proof.
 destruct tr as [st room tag]. constructor.
 - rewrite <-TraceEntry.entry_ren;exact(m _ st).
 - rewrite <-TraceEntry.comparison_room_ren;exact(m _ room).
 - pose proof(m _ tag)as r;rewrite TagInductionRules.model_ren in r;exact r.
Qed.
Definition ready e tags c x l := TagPackets.ready_formula (e 0) tags c x l.
Lemma choose G e tags d C s T Z (tr:Agreement.trace G e tags)(a:measured G e d C s T)
 (use:forall J f,mv G J f->forall x l,derives J(ready(act f e)(rn f tags)(rn f(key a))x l)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(pkt:=TagInduction.typing _ _ _ _ _ _ _ _ _ (Resources.original _ _ (resources _ _ _ tr))
   (Agreement.tagger _ _ _ tr)(tree a)).
 eapply(TagPackets.open_packet _ _ _ _ _ pkt);intros J f m x l [tag paidx paidl].
 exact(use J f m x l(and_intro _ _ _ tag(and_intro _ _ _ paidx paidl))).
Qed.

Lemma both G e tags d C s T U Z (tr:Agreement.trace G e tags)
 (a:measured G e d C s T)(b:measured G e d C s U)
 (use:forall J f,mv G J f->forall x l y m,
   derives J(ready(act f e)(rn f tags)(rn f(key a))x l)->
   derives J(ready(act f e)(rn f tags)(rn f(key b))y m)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(choose _ _ _ _ _ _ _ _ tr a);intros J f mf x l A.
 eapply(choose _ _ _ _ _ _ _ _ (trace_move _ _ _ _ _ mf tr)(move _ _ _ _ _ _ _ _ mf b)).
 intros I g mg y m B.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert(comp:mv G I (fun i=>g(f i)))by(intros F H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ H))). apply(use I (fun i=>g(f i)) comp (rn g x)(rn g l)y m).
 - pose proof(mg _ A)as r;unfold ready in *;rewrite TagPackets.formula_ren in r.
   unfold act in *;rewrite !ArithmeticEquality.rename_term_comp in r;exact r.
 - unfold ready,act in *;cbn [move key] in B;rewrite !ArithmeticEquality.rename_term_comp in B;exact B.
Qed.
