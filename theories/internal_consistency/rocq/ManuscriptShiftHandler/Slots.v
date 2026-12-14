(** The actual replay occurrences.  The strict inequality pays the successor
    cutoff at a binder using the original parent's serialized proof key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticCallArguments ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause CutPlan.
From ManuscriptArithmeticDecoration Require SubjectTags TagInduction.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptShiftNodes Require Node Physical Children.
From ManuscriptShiftInduction Require Emit SiteRows.
From ManuscriptShiftSchema Require Schema Query.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation sl:=CutPlan.at_slot.
Local Abbreviation kids_of op a:=(RuleGraph.kids(TaggedReplay.instruction op)a).
Local Abbreviation row W R c j:=(fact R(Succ W)Tree[c;j]).
Definition data (e:env)c j p y parent:=And(row(e 1)(e 2)c j)(And(row(e 5)(e 6)p y)
 (And(RoundLogic.call Schema.K[c;j;p;y]e)(Le(Succ c)parent))).
Definition all_rows G e op a b ps qs:=forall i,In i(TagInduction.selected op)->
 derives G(data e(sl ps i)(sl(kids_of op a)i)(sl qs i)(sl(kids_of op b)i)(Node.key op a ps)).
Lemma selected_index op i (chosen:In i(TagInduction.selected op)):i<kids op.
Proof. destruct op;cbn [TagInduction.selected In kids]in *;intuition lia. Qed.
Lemma length_kids op a:length(kids_of op a)=kids op.
Proof. destruct op;reflexivity. Qed.
Lemma strict G op a ps i (size:length ps=kids op)(inside:i<kids op):
 derives G(Le(Succ(sl ps i))(Node.key op a ps)).
Proof.
 set(z:=fun _:nat=>Zero);pose proof(TaggerView.below G op(Node.reg op a ps z)i inside)as h.
 rewrite Node.exact_key in h by exact size.
 assert(look:Node.reg op a ps z(S(fields op)+i)=sl ps i).
 { destruct op;destruct i as [|[|[|i]]];cbn[kids]in inside;try lia;reflexivity. }
 now rewrite look in h.
Qed.
Lemma collect G e v op a b ps qs (size:length ps=kids op)
 (old:CutPlan.source_children G e v ps(kids_of op a))
 (new:MeasuredGraft.written G(e 5)(e 6)qs(kids_of op b))
 (links:Emit.children G Schema.K e(TaggedReplay.instruction op)a b ps qs):all_rows G e op a b ps qs.
Proof.
 intros i chosen;pose(inside:=selected_index _ _ chosen).
 assert(oa:i<length(kids_of op a))by(now rewrite length_kids).
 assert(ob:i<length(kids_of op b))by(now rewrite length_kids).
 exact(and_intro _ _ _ (fst(old i oa))(and_intro _ _ _ (SiteRows.written _ _ _ _ _ i ob new)
 (and_intro _ _ _ (SiteRows.observed _ _ _ _ _ _ _ _ i ob links(Children.typed _ op a i chosen))
 (strict _ op a ps i size inside)))).
Qed.
Lemma move G J f e op a b ps qs(m:mv G J f)(rows:all_rows G e op a b ps qs):
 all_rows J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs).
Proof.
 intros i hit;pose proof(m _ (rows i hit))as h;unfold data,Node.key in h|-*;cbn[rename_formula]in h;
 rewrite !fact_rename,RoundLogic.call_ren in h;cbn[map rename_term]in h;
 rewrite !CutPlan.slot_ren,!CutClause.kids_ren,Emit.digit_ren in h;exact h.
Qed.
Definition next_cut (up:bool)k:=if up then Succ k else k.
Lemma pay G (up:bool) k c p Q (smaller:derives G(Le(Succ c)p))(fee:derives G(Le(Add k p)Q)):
 derives G(Le(Add(next_cut up k)c)Q).
Proof.
 destruct up;cbn[next_cut].
 - eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor]|].
   exact(transitive _ _ _ _ (ArithmeticAdditionOrder.right_monotone _ _ _ k smaller)fee).
 - exact(transitive _ _ _ _ (ArithmeticAdditionOrder.right_monotone _ _ _ k(ArithmeticCallBounds.forget_successor _ _ _ smaller))fee).
Qed.
Lemma invoke G e c p parent d C s T d' C' s' T' up k a t m u l
 (known:derives G(data e c(tj d C s T)p(tj d' C' s' T')parent))(inc:derives G(Le(e 1)(e 5)))
 (left:derives G(Schema.tag e true c t m))(right:derives G(Schema.tag e false p u l))
 (image:derives G(Schema.edge e(next_cut up k)a s s'))(kc:derives G(Le(Add k parent)(e 5)))(amount:derives G(Le a(e 5))):
 derives G(Schema.edge e(next_cut up k)a t u).
Proof.
 pose(rem:=and_right _ _ _ known);pose(ticket:=and_right _ _ _ rem).
 exact(Query.at_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ ticket)inc(and_left _ _ _ known)
 (and_left _ _ _ rem)left right image(pay _ up _ _ _ _ (and_right _ _ _ ticket)kc)amount).
Qed.
Print Assumptions collect.
Print Assumptions invoke.
