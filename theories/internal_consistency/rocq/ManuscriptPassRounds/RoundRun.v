(** Execute degrees low+length-1 down through low, including the empty run.
    The returned tape retains the exact input and every consecutive pass. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedDigits ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPrefixRules.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Export RoundStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Record request:=job {length:term; low:term; width:term; raw:term; depth:term; subject:term; labels:term;
 height:term; maximum:term; radix:term; tower:term; base:term}.
Definition initial p v:=fields[width p;raw p;subject p;labels p;Zero;Zero;v](fun _=>Zero).
Definition params p:=fields[length p;record_code(fun _=>Add(maximum p)(raw p));record_code(initial p Zero);
 width p;raw p;depth p;subject p;labels p;low p;height p;maximum p;radix p;tower p;base p](fun _=>Zero).
Definition input p v:=And(valid(params p))(And(ArithmeticBoundedDigits.digitF(tower p)(radix p)(base p)v)
 (And(Le(width p)v)(And(Le(index(params p)(length p))(height p))
 (And(Le(Add(low p)(length p))(Succ(width p)))(source(params p)(initial p v)))))).
Definition result p:=state edge_code live_code(length p)(params p).
Definition map_request (f:term->term) p:=job(f(length p))(f(low p))(f(width p))(f(raw p))(f(depth p))(f(subject p))
 (f(labels p))(f(height p))(f(maximum p))(f(radix p))(f(tower p))(f(base p)).
Lemma result_ren p f:rename_formula f(result p)=result(map_request(rename_term f)p).
Proof. unfold result;rewrite state_ren;apply state_ext.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]];try reflexivity;
 unfold mapped,params;cbn [fields];rewrite record_ren;reflexivity.
Qed.
Theorem construct G p v (H:derives G(input p v)):derives G(result p).
Proof.
 pose(e:=params p);pose(a:=initial p v).
 pose(sg:=and_left _ _ _ H);pose(r1:=and_right _ _ _ H);pose(r2:=and_right _ _ _ r1);
 pose(r3:=and_right _ _ _ r2);pose(r4:=and_right _ _ _ r3).
 pose(sel:=RoundSlot.first G e v (and_left _ _ _ r1)).
 pose(last:=and_left _ _ _ r3).
 pose(pos:=transitive _ _ _ _ (RoundSlot.index_mono G e Zero(length p)(zero _ _)) last).
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg pos).
 pose(vb:=and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ node sel)).
 pose(W:=transitive _ _ _ _ (and_left _ _ _ r2) vb).
 pose(src:=and_right _ _ _ r4).
 assert(B:forall j,j<7->derives G(Le(a j)(pool e))).
 { assert(W0:derives G(Le(width p)(pool e)))by (eapply transitive;[exact W|apply ArithmeticAdditionCancellation.extend_right]).
   intros [|[|[|[|[|[|[|j]]]]]]] k;try lia.
   - exact W0.
   - apply ArithmeticDigitBounds.extend_left.
   - eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 (and_left _ _ _ (and_right _ _ _ src)))|exact W0].
   - eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 (and_right _ _ _ (and_right _ _ _ src)))|exact W0].
   - apply zero.
   - apply zero.
   - eapply transitive;[exact vb|apply ArithmeticAdditionCancellation.extend_right]. }
 apply(RoundChain.run _ frame_code edge_code live_code e edge_small live_small rule).
 - rewrite frame_call;apply and_intro;[exact sg|apply and_intro;[exact last|apply and_intro;[exact(and_left _ _ _ r4)|apply eq_reflexivity]]].
 - apply(record_bound _ a e);intros;apply B;lia.
 - rewrite live_call;apply(put_live _ _ _ _ a B);apply and_intro;[apply eq_reflexivity|].
   apply and_intro;[exact src|apply and_intro;[apply reflexive|apply and_intro;[exact sel|exact(and_left _ _ _ r2)]]].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13
 (let p:=job(Var 12)(Var 11)(Var 10)(Var 9)(Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1) in
  Imp(input p(Var 0))(result p)).
Theorem universal:derives [] sentence.
Proof. do 13 apply all_intro;apply imp_intro;eapply construct,here. Qed.
(** Read any adjacent pair on the very same tape, with its literal pass row.
    The returned local fields decode both state digits and the remaining degree. *)
Lemma round_at G e T n x i (P:derives G(intact edge_code T(e 1)(e 2)n x e))(I:derives G(Le(Succ i)n)):
 derives G(line edge_code T(e 1)i e).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))) I)as R.
 rewrite at_index in R;exact R. Qed.
Definition open_edge G e i x y Z (H:derives G(edge e i x y))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,
 (forall j,j<13->derives J(Le(a j)(pool(mapped(rename_term f)e))))->
 derives J(edge_fields(mapped(rename_term f)e)(rename_term f i)(rename_term f x)(rename_term f y)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 13 _ edge_template [i;x;y] e _ H);intros J f m a B P.
 cbn [map] in P;rewrite edge_exact in P;exact(use _ _ m _ B P). Qed.
Print Assumptions construct.
Print Assumptions universal.
Print Assumptions round_at.
