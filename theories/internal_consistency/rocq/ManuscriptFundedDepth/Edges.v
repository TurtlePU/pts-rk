(** Each physical binder increments both decoded depths. A weakening edge
    also preserves the offset stored in the fifth field. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedDepth Require Import DepthRows.
From ManuscriptCutTip Require Step.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticBoundedDigits
 ArithmeticFiniteComprehension ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma advance_num G e code n i p next
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (old:derives G(num e code(Add n i)))(before:derives G(num e code p))(after:derives G(num e next(Succ p))):
 derives G(num e next(Add n(Succ i))).
Proof.
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ raw before old).
 eapply two_equal;[apply eq_reflexivity| |exact after].
 eapply ArithmeticEquality.transitivity;[exact(ArithmeticEquality.successor _ _ _ eq)|apply ArithmeticEquality.symmetry,arithmetic,addition_successor].
Qed.
Definition funds(e:env):=And(model(e 5)(e 6)(Succ(e 5)))(Le(CutSpine.word e)(e 5)).
Lemma funds_ren e f:rename_formula f(funds e)=funds(mapped(rn f)e).
Proof. unfold funds,CutSpine.word,ManuscriptArithmeticPass.Workspace.price;cbn [rename_formula];rewrite model_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma decoded G cut e T i n m u x y v (bank:derives G(funds e))(old:derives G(state cut e T i n m u))
 (ends:derives G(Step.digits e T i x y))(link:derives G(CutSpine.link cut e v i x y)):
 derives G(state cut e T(Succ i)n m u).
Proof.
 pose(raw:=and_left _ _ _ bank);pose(data:=and_right _ _ _ link);cbn[ArithmeticClauseInvariant.formulas]in data.
 pose(xeq:=and_left _ _ _ data);pose(yeq:=and_left _ _ _(and_right _ _ _ data)).
 pose(prev:=DepthRows.read G cut e v T i n m u old(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ xeq
   (and_left _ _ _(and_right _ _ _ ends)))).
 eapply(DepthRows.put G cut e(Step.next v)T(Succ i)n m u).
 - exact(transitive _ _ _ _ (left_equality _ _ _ _ yeq(and_left _ _ _ ends))(and_right _ _ _ bank)).
 - exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ yeq(and_right _ _ _(and_right _ _ _ ends))).
 - apply and_intro;[eapply(advance_num G e(v 0)n i(v 5)(v 7)raw(and_left _ _ _ prev));pull data|].
   apply and_intro;[eapply(advance_num G e(v 2)m i(v 6)(v 8)raw(and_left _ _ _(and_right _ _ _ prev)));pull data|].
   destruct cut;[apply eq_reflexivity|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.symmetry;pull data|exact(and_right _ _ _(and_right _ _ _ prev))].
Qed.
Lemma line G cut e T i n m u (bank:derives G(funds e))(old:derives G(state cut e T i n m u))
 (step:derives G(RoundPath.line(CutSpine.edge_code cut)T(CutSpine.word e)i e)):
 derives G(state cut e T(Succ i)n m u).
Proof.
 eapply(RoundPath.read_line _ _ _ _ _ _ _ step);intros J f move x y xb yb d;rewrite state_ren.
 pose proof(move _ bank)as b;rewrite funds_ren in b.
 pose proof(move _ old)as p;rewrite state_ren in p.
 pose proof(and_right _ _ _(and_right _ _ _ d))as action;rewrite CutSpine.edge_at in action.
 pose proof(and_intro _ _ _ yb(and_intro _ _ _ (and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))))as ends.
 eapply(RoundLogic.eliminate J 12 _ (CutSpine.template cut)[rn f i;x;y](mapped(rn f)e) _ action).
 intros K g mv v fit data;cbn [map]in data;rewrite CutSpine.link_at in data;rewrite state_ren.
 pose proof(mv _ b)as B;rewrite funds_ren in B.
 pose proof(mv _ p)as P;rewrite state_ren in P.
 change(derives J(Step.digits (mapped(rn f)e)(rn f T)(rn f i)x y))in ends.
 pose proof(mv _ ends)as D;rewrite Step.digits_ren in D.
 exact(decoded _ _ _ _ _ _ _ _ _ _ v B P D data).
Qed.
