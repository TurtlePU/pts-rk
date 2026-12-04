(** Invert the very tagger row supplied by the caller at a known physical
    source constructor. The clause exposes both its outputs and its children. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveClosureSyntax ArithmeticCallArguments ArithmeticClauseFormula ArithmeticFiniteComprehension ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTreeDeductions ArithmeticSuccessorDeductions ArithmeticSourceModelWitnesses.
From ManuscriptSourceSix Require Export SignedChildren.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagInductionRules.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition child_rows G V H k a:=forall i xs,nth_error(SubjectTags.inputs k a)i=Some xs->derives G(fact H(Succ V)Tree xs).
Lemma actual G V H c x h Z (model:derives G(SubjectTags.model V H))(P:derives G(SubjectTags.row V H c x h))
 (use:forall k J f a,extends G J f->derives J(Eq(node k a)(rn f c))->derives J(Eq(data k a)(rn f x))->
 derives J(Eq(marks k a)(rn f h))->child_rows J(rn f V)(rn f H)k a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(run SubjectTags.program);[|eapply member_instance;[exact model|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)]].
 assert(each:forall k,branch(SubjectTags.clause k) G V Zero Zero H(Succ V)(invoke Tree[c;x;h])Z).
 { intro k;pose(r:=SubjectTags.clause k);pose(d:=ArithmeticClauseFormula.local_count(ArithmeticRelativeHornSyntax.body r)).
   pose(D:=here(ArithmeticBoundedQuantifierBlocks.context d V G)(ArithmeticRelativeHornActions.matrix r Zero Zero H(Succ V)(invoke Tree[c;x;h]))).
   apply(use k _ (fun i=>d+i)Var (under_block d G V _)).
   1-3:first[exact(ArithmeticRelativeHornArguments.argument _ r _ _ _ _ Tree [node k Var;data k Var;marks k Var] [c;x;h] 0 eq_refl D)|
   exact(ArithmeticRelativeHornArguments.argument _ r _ _ _ _ Tree [node k Var;data k Var;marks k Var] [c;x;h] 1 eq_refl D)|
   exact(ArithmeticRelativeHornArguments.argument _ r _ _ _ _ Tree [node k Var;data k Var;marks k Var] [c;x;h] 2 eq_refl D)].
   intros i ys hit. assert(rec:ArithmeticRelativeHornSyntax.recursive r=map(invoke Tree)(SubjectTags.inputs k Var))by(destruct k;reflexivity).
   eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H (Succ V) (invoke Tree[c;x;h]) i Tree ys).
   - rewrite rec,length_map;apply nth_error_Some;rewrite hit;discriminate.
   - rewrite rec.
     apply nth_error_nth;rewrite nth_error_map,hit;reflexivity.
   - exact D. }
 unfold SubjectTags.program;generalize SubjectTags.all;intros ks;induction ks as [|k rest ih];[exact tt|exact(each k,ih)].
Qed.
Lemma different G:forall a b:StructuralCodes.code,a<>b->derives G(Eq(literal a)(literal b))->derives G Bot.
Proof.
 induction a as [i|x ix y iy];intros [j|s t] ne E.
 - eapply imp_elim;[apply(ArithmeticCallBounds.numeral_distinct (tag_number i)(tag_number j));intros h;apply ne,f_equal,tag_injective,h|exact E].
 - exact(ArithmeticTreeDeductions.pair_small G (literal s)(literal t)(tag_number i)(tag_bound i)(symmetry _ _ _ E)).
 - exact(ArithmeticTreeDeductions.pair_small G (literal x)(literal y)(tag_number j)(tag_bound j) E).
 - destruct (Nat.eq_dec (encode x)(encode s))as [eq|neq].
   + pose proof(encode_injective _ _ eq)as h;subst s;eapply (iy t);[congruence|eapply ArithmeticPairDeductions.second;exact E].
   + eapply(ix s);[congruence|eapply ArithmeticPairDeductions.first;exact E].
Qed.
Lemma only G k z a b (ne:k<>z)(same:derives G(Eq(node k a)(node z b))):derives G Bot.
Proof.
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ same).
 pose(rule:=ArithmeticPairDeductions.first _ _ _ _ _ tail).
 pose(tag:=ArithmeticPairDeductions.first _ _ _ _ _ rule).
 eapply(different G (encode_nat(number k))(encode_nat(number z)));[|exact tag].
 destruct k,z;first[discriminate|congruence].
Qed.
Lemma at_node G V H k a x h Z (M:derives G(SubjectTags.model V H))(P:derives G(SubjectTags.row V H(node k a)x h))
 (use:forall J f b,extends G J f->derives J(Eq(node k b)(node k(act(rn f)a)))->derives J(Eq(data k b)(rn f x))->
 derives J(Eq(marks k b)(rn f h))->child_rows J(rn f V)(rn f H)k b->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply actual;[exact M|exact P|]. intros s J f b mv root dx hx children;rewrite node_ren in root.
 destruct (Nat.eq_dec (number k)(number s))as [eq|neq].
 - assert(s=k)by(destruct k,s;first[reflexivity|discriminate]);subst s;exact(use J f b mv root dx hx children).
 - apply false_elim;eapply only;[|exact root];congruence.
Qed.
Print Assumptions actual.
Print Assumptions at_node.
Lemma parameter G k a b i (inside:i<fields k)(root:derives G(Eq(node k a)(node k b))):
 derives G(Eq(a(1+i))(b(1+i))).
Proof.
 pose(t:=ArithmeticPairDeductions.second _ _ _ _ _ root).
 pose(p:=ArithmeticPairDeductions.second _ _ _ _ _(ArithmeticPairDeductions.first _ _ _ _ _ t)).
 pose proof(SignedChildren.field G i (map a(seq 1(fields k)))(map b(seq 1(fields k))) ltac:(rewrite length_map,length_seq;exact inside)
 ltac:(rewrite !length_map;reflexivity) p)as E;now rewrite !RuleStorage.slot in E by exact inside.
Qed.
Lemma child_code G k a b i (inside:i<kids k)(root:derives G(Eq(node k a)(node k b))):
 derives G(Eq(a(S(fields k)+i))(b(S(fields k)+i))).
Proof.
 pose(p:=ArithmeticPairDeductions.second _ _ _ _ _(ArithmeticPairDeductions.second _ _ _ _ _ root)).
 pose proof(SignedChildren.field G i (map a(seq(S(fields k))(kids k)))(map b(seq(S(fields k))(kids k))) ltac:(rewrite length_map,length_seq;exact inside)
 ltac:(rewrite !length_map;reflexivity) p)as E;now rewrite !RuleStorage.slot in E by exact inside.
Qed.
Lemma below G k a i (inside:i<kids k):derives G(Le(Succ(a(S(fields k)+i)))(node k a)).
Proof.
 unfold node. rewrite <-(RuleStorage.slot a(kids k)(S(fields k))i inside).
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma model_ren V H f:rename_formula f(SubjectTags.model V H)=SubjectTags.model(rn f V)(rn f H).
Proof. unfold SubjectTags.model,SubjectTags.table;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma children_move G V H k a J f (mv:extends G J f)(kids:child_rows G V H k a):child_rows J(rn f V)(rn f H)k(act(rn f)a).
Proof.
 intros i xs hit.
 replace (SubjectTags.inputs k(act(rn f)a))with(map(map(rn f))(SubjectTags.inputs k a))in hit by(destruct k;reflexivity).
 rewrite nth_error_map in hit;destruct(nth_error(SubjectTags.inputs k a)i)as [ys|]eqn:E;inversion hit;subst xs.
 pose proof(mv _ (kids _ _ E))as R;rewrite fact_rename in R;exact R.
Qed.
Theorem conversion_child G V H a x h (M:derives G(SubjectTags.model V H))(P:derives G(SubjectTags.row V H(node conversion_case a)x h)):
 derives G(SubjectTags.row V H(a 7)x h).
Proof.
 eapply at_node;[exact M|exact P|]. intros J f b mv root eqx eqh children.
 unfold SubjectTags.row;rewrite fact_rename. eapply ArithmeticCallArguments.three_equal;
 [exact(child_code J conversion_case b (act(rn f)a) 0 ltac:(cbn;lia) root)|exact eqx|exact eqh|exact(children 0 _ eq_refl)].
Qed.
Print Assumptions conversion_child.
