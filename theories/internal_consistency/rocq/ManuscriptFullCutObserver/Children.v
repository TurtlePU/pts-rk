(** Query the actual selected physical children. Only the domain/body
    boundary changes the cutoff and the active replacement. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticOffsetShiftProgram ArithmeticNaturalFunctionality ArithmeticTypedSourceApplicationRules
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds.
From ManuscriptFundedBinders Require Guards Shape.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutPlan.
From ManuscriptShiftNodes Require Node Physical Space.
From ManuscriptShiftInduction Require Selected.
From ManuscriptFullCutSyntax Require Bank Nodes.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagInduction.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Rows Read Schema.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw e:=(ArithmeticCheckerFacts.model(e 1)(e 2)(Succ(e 1))).
Local Abbreviation op_of:=TaggedReplay.instruction.

Record input G e a k full marks u n:Type:=Input {
 base:derives G(Schema.num e[e 12;n]);level:derives G(Schema.num e[a 0;Succ(Add n k)]);
 donor:derives G(Schema.tag e true(e 9)full marks);
 lifted:derives G(Schema.raised e k full u);small:le G u(Schema.bound e)
}.
Local Arguments Input {_ _ _ _ _ _ _ _}.
Arguments base {_ _ _ _ _ _ _ _} _.
Arguments level {_ _ _ _ _ _ _ _} _.
Arguments donor {_ _ _ _ _ _ _ _} _.
Arguments lifted {_ _ _ _ _ _ _ _} _.
Arguments small {_ _ _ _ _ _ _ _} _.
Lemma input_move G J f e a k full marks u n (m:mv G J f)(D:input G e a k full marks u n):
 input J(act f e)(act f a)(rn f k)(rn f full)(rn f marks)(rn f u)(rn f n).
Proof.
 destruct D as [b l t r sz];constructor.
 - pose proof(m _ b)as z;unfold Schema.num in z;rewrite fact_rename in z;exact z.
 - pose proof(m _ l)as z;unfold Schema.num in z;rewrite fact_rename in z;exact z.
 - pose proof(m _ t)as z;unfold Schema.tag,SubjectTags.row in z;rewrite fact_rename in z;cbn [rename_term map]in z;rewrite TagPackets.ceiling_ren in z;exact z.
 - pose proof(m _ r)as z;unfold Schema.raised,Schema.offset in z;cbn [rename_formula]in z;rewrite ArithmeticOffsetShiftProgram.fact_rename in z;exact z.
 - pose proof(m _ sz)as z;cbn [rename_formula]in z;unfold Schema.bound,Space.fields in z;
   cbn[rename_term]in z;rewrite !TagPackets.ceiling_ren in z;exact z.
Qed.
Lemma deeper G e op a n k (md:derives G(raw e))
 (kind:{op=product_case}+{op=lambda_case})
 (guard:derives G(RuleGraph.guard(e 1)(e 2)(op_of op)a))
 (here0:derives G(Schema.num e[a 0;Succ(Add n k)])):
 derives G(Schema.num e[a 3;Succ(Add n(Succ k))]).
Proof.
 assert(rows:(derives G(Schema.num e[a 0;a 2])*derives G(Schema.num e[a 3;Succ(a 2)]))%type).
 { destruct kind as [h|h];subst op;first[exact(fst(Guards.original _ Shape.product _ _ _ guard))|
    exact(fst(Guards.original _ Shape.abstraction _ _ _ guard))]. }
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ md(fst rows)here0).
 eapply two_equal;[apply eq_reflexivity| |exact(snd rows)].
 apply ArithmeticEquality.successor;eapply ArithmeticEquality.transitivity;[exact eq|].
 apply ArithmeticEquality.symmetry,arithmetic,addition_successor.
Qed.
Definition raised G e k full u v:Type:=
 (derives G(Bank.lift(e 25)(e 26)u v)*
  derives G(Schema.raised e(Succ k)full v)*le G v(Schema.bound e))%type.
Lemma at_slot G e c j p y d C s T dd D v A k u n full marks l lm r rm
 (lc:j=tj d C s T)(rc:y=tj dd D v A)
 (rows:derives G(Rows.data e c j p y))(inc:le G(e 1)(e 5))
 (left:derives G(Schema.tag e true c l lm))(right:derives G(Schema.tag e false p r rm))
 (root:derives G(Schema.tag e true(e 9)full marks))(orig:derives G(Schema.num e[e 12;n]))
 (dep:derives G(Schema.num e[d;Succ(Add n k)]))(lift:derives G(Schema.raised e k full u))(sz:le G u(Schema.bound e)):
 derives G(Schema.cut e k u l r).
Proof.
 subst j y;pose(rest:=and_right _ _ _ rows).
 exact(Read.at_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ rest)
  inc(and_left _ _ _ rows)(and_left _ _ _ rest)left right root orig dep lift sz).
Qed.
Local Ltac slot i rows inc left right root orig depth0 lift0 fit:=
 let seen:=constr:(rows i ltac:(cbn[TagInduction.selected In];intuition))in
 eapply at_slot;[reflexivity|reflexivity|exact seen|exact inc|exact left|exact right|exact root|exact orig|exact depth0|exact lift0|exact fit].
Definition extra G e k full u v op a b:Type:=match op with
 |product_case|lambda_case=>raised G e k full u v
 |variable_case=>derives G(ArithmeticIndexBump.bump k(b 5)(a 5))|_=>unit end.
Theorem run G e op a b ps qs k u v n full marks l r
 (inc:le G(e 1)(e 5))(md:derives G(raw e))(guard:derives G(RuleGraph.guard(e 1)(e 2)(op_of op)a))
 (p:input G e a k full marks u n)(ex:extra G e k full u v op a b)
 (rows:Rows.all_rows G e op a b ps qs)
 (left:Physical.children G(Storage.ceiling(e 1))(e 21)op ps l)
 (right:Physical.children G(Storage.ceiling(e 5))(e 22)op qs r):
 Nodes.children G(e 25)(e 26)k u v op a b l r.
Proof.
 destruct p as [orig depth0 root lift0 fit].
 destruct op;[exact tt|exact ex| | | |].
 1-3:destruct left as [l0 l1],right as [r0 r1].
 1-2:destruct ex as [[sh lift1]fit1];split;[exact sh|split].
 - slot 0 rows inc l0 r0 root orig depth0 lift0 fit.
 - pose(dep:=deeper _ _ _ _ _ _ md(left eq_refl)guard depth0).
   slot 1 rows inc l1 r1 root orig dep lift1 fit1.
 - slot 0 rows inc l0 r0 root orig depth0 lift0 fit.
 - pose(dep:=deeper _ _ _ _ _ _ md(right eq_refl)guard depth0).
   slot 2 rows inc l1 r1 root orig dep lift1 fit1.
 - split;[slot 0 rows inc l0 r0 root orig depth0 lift0 fit|slot 1 rows inc l1 r1 root orig depth0 lift0 fit].
 - slot 0 rows inc left right root orig depth0 lift0 fit.
Qed.
Print Assumptions run.
