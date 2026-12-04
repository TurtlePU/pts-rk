(** Invert a given physical tagger row at its literal replay key.  The
    conversion proof and every other unselected premise stay in the key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticEquality.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutPlan.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptSourceSix Require TaggerView TaggerFunction.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptShiftNodes Require Node.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation zeroes:=(fun _:nat=>Zero).
Definition wires op (p:env):env:=fun i=>p(S(fields op+kids op)+i).
Definition row_at G V H ps i (v:env) j:=derives G(SubjectTags.row V H(nth i ps Zero)(v j)(v(S j))).
Definition children G V H op ps v:Type:=match op with
 |sort_case|variable_case=>unit
 |product_case|application_case=>(row_at G V H ps 0 v 0*row_at G V H ps 1 v 2)%type
 |lambda_case=>(row_at G V H ps 0 v 0*row_at G V H ps 2 v 2)%type
 |conversion_case=>row_at G V H ps 0 v 0 end.
Lemma slot op a ps i f (ok:i<kids op):
 rn f(Node.reg op a ps zeroes(S(fields op)+i))=nth i(map(rn f)ps)Zero.
Proof. destruct op;destruct i as [|[|[|i]]];cbn [kids] in ok;try lia;apply CutPlan.slot_ren. Qed.
Lemma at_slot G V H op a ps b f i x m (ok:i<kids op)
 (key:derives G(Eq(node op b)(node op(fun i=>rn f(Node.reg op a ps zeroes i)))))
 (row:derives G(SubjectTags.row V H(b(S(fields op)+i))x m)):
 derives G(SubjectTags.row V H(nth i(map(rn f)ps)Zero)x m).
Proof.
 pose proof(TaggerView.child_code _ _ _ _ _ ok key)as eq;rewrite <-(slot op a ps i f ok).
 exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ eq(eq_reflexivity _ _)(eq_reflexivity _ _)row).
Qed.
Lemma premise_rows G V H op a ps b f
 (key:derives G(Eq(node op b)(node op(fun i=>rn f(Node.reg op a ps zeroes i)))))
 (physical:TaggerView.child_rows G V H op b):children G V H op(map(rn f)ps)(wires op b).
Proof.
 destruct op;cbn [children];try exact tt;try split.
 all:lazymatch type of key with derives _ (Eq(node ?kind _)_)=> first[exact(at_slot G V H kind a ps b f 0 _ _ ltac:(cbn;lia)key(physical 0 _ eq_refl))|
  exact(at_slot G V H kind a ps b f 1 _ _ ltac:(cbn;lia)key(physical 1 _ eq_refl))|
  exact(at_slot G V H kind a ps b f 2 _ _ ltac:(cbn;lia)key(physical 1 _ eq_refl))]end.
Qed.
Lemma names G op a ps b f
 (key:derives G(Eq(node op b)(node op(fun i=>rn f(Node.reg op a ps zeroes i))))):
 (derives G(Eq(data op b)(Node.full op(act f a)(wires op b)))*
  derives G(Eq(SubjectTags.marks op b)(Node.marks op(act f a)(wires op b))))%type.
Proof.
 pose(field:=fun i h=>TaggerView.parameter _ _ _ _ i h key).
 destruct op;split;unfold Node.full,Node.marks;cbn [TaggedReplay.full TaggedReplay.labels data SubjectTags.marks];unfold grades;
 repeat first[solve[apply eq_reflexivity]|solve[exact(field 2 ltac:(cbn;lia))]|solve[exact(field 4 ltac:(cbn;lia))]|
 solve[exact(field 5 ltac:(cbn;lia))]|solve[exact(field 6 ltac:(cbn;lia))]|
 apply ArithmeticBinaryConstructors.binary_equal|apply TaggerFunction.uni].
Qed.
Theorem open_tag G V H op a ps x m Z (arity:length ps=kids op)(tags:derives G(SubjectTags.model V H))
 (row:derives G(SubjectTags.row V H(Node.key op a ps)x m))
 (use:forall J f,mv G J f->forall v,children J(rn f V)(rn f H)op(map(rn f)ps)v->
   derives J(Eq(Node.full op(act f a)v)(rn f x))->derives J(Eq(Node.marks op(act f a)v)(rn f m))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 rewrite <-(Node.exact_key op a ps zeroes arity)in row.
 eapply(TaggerView.at_node _ _ _ op _ _ _ _ tags row);intros J f b move key dx dm.
 intro ch;pose(h:=names _ op a ps b f key).
 exact(use J f move(wires op b)(premise_rows _ _ _ op a ps b f key ch)
 (transitivity _ _ _ _ (symmetry _ _ _ (fst h))dx)(transitivity _ _ _ _ (symmetry _ _ _ (snd h))dm)).
Qed.
Print Assumptions open_tag.
