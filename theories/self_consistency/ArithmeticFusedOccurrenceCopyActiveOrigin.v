(** The only source of a nonleaf in a guarded substitution is the
    original constructor of that kind or the selected variable. This
    classification preserves the exact root rank row and both old
    children, independently of the operator's old redex flag. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticOperationLeaves
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSubstitutionNodeView ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyShiftOrigin
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation sub0:=ArithmeticOccurrenceCopyDescent.subterm. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation ranked:=ArithmeticFusedOccurrenceCopyShiftOrigin.ranked.
Definition compatible (q w:mode):=match q,w with LamNode,LamNode|PiNode,PiNode|AppNode,AppNode=>Eq Zero Zero|_,_=>Bot end.
Definition same_kind G cb q outer k x f t u b (M:derives G(cm cb))(H:derives G(sub0 cb k x(binary(tag q)f t)(binary(tag outer)u b))):derives G(compatible q outer).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3(cb 0));[|exact(ArithmeticSubstitutionNodeView.node_view G q(cb 0)(cb 1)k x f t(binary(tag outer)u b)(and_left _ _ _ M)H)].
 match goal with |-derives (?A::?J) _=>pose proof(and_left _ _ _ (here J A)) as E end;unfold up in E;rewrite binary_rename in E.
 destruct q,outer;first[apply eq_reflexivity|eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Defined.
Definition name G cb k x e c old outer y z a (M:derives G(cm cb))
 (H:derives G(moves cb k x e(unary TVar c)old(binary(tag outer)y z)a)):
 derives G(raw(cb 1)(Succ(cb 0))Natural[c;k]).
Proof.
 eapply ArithmeticOccurrenceVariableAction.copy;[exact M|exact H|];intros K f mv;split.
 - intros v eq label;rewrite binary_rename in eq;apply false_elim;destruct outer;solve[eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq];discriminate].
 - intros num _ _;rewrite ArithmeticCheckerFacts.fact_rename;exact num.
Defined.
Theorem at_node G p cb d n t l g h k x e outer y z a X
 (M:derives G(model_at p))(D:derives G(entry p d n t l g h))(CM:derives G(cm cb))
 (H:derives G(moves cb k x e t l(binary(tag outer)y z)a))
 (hit:forall K f,ext G K f->derives K(picked(ren f cb)(rn f k)(rn f t))->derives K(rename_formula f X))
 (go:forall K f old s,ext G K f->let q:=ranked outer old in derives K(Eq(s 0)(rn f d))->derives K(Eq(s 1)(rn f n))->
 derives K(Eq(source q s)(rn f t))->derives K(Eq(stamp q s)(rn f l))->derives K(Eq(grade q s)(rn f g))->derives K(Eq(flag q)(rn f h))->
 data K q(ren f p)s->derives K(rename_formula f X)):derives G X.
Proof.
 eapply (invert G p d n t l g h X M D);intros K f mv q s room ed en et el eg eh tests inputs.
 pose proof(mv _ CM) as m;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m.
 pose proof(mv _ H) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename in cp.
 assert (C:derives K(moves(ren f cb)(rn f k)(rn f x)(rn f e)(source q s)(rn f l)(binary(tag outer)(rn f y)(rn f z))(rn f a))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];repeat first[split|apply eq_reflexivity|apply symmetry;exact et|exact tt]. }
 destruct q as [bit|bit|bit].
 - destruct bit.
   + eapply (hit K f mv);eapply (ArithmeticFusedOccurrenceCopyChoice.select K(ren f cb)(rn f k)(rn f t)(s 2));[apply symmetry;exact et|].
     exact(name K(ren f cb)(rn f k)(rn f x)(rn f e)(s 2)(rn f l)outer(rn f y)(rn f z)(rn f a)m C).
   + pose (err:=ArithmeticOperationLeaves.substitution_sort_value K(rn f(cb 0))(rn f(cb 1))(Succ(rn f(cb 0)))(rn f k)(rn f x)(s 2)(binary(tag outer)(rn f y)(rn f z))(and_left _ _ _ m)(and_left _ _ _ C)).
     apply false_elim;destruct outer;solve[eapply ArithmeticTreeDeductions.unary_distinct;[|exact err];discriminate].
 - assert (E:derives K(compatible(node(Binder bit))outer)) by (eapply same_kind;[exact m|destruct bit;eapply and_left;exact C]).
   destruct bit,outer;try solve[apply false_elim;exact E].
   all:eapply (go K f false s mv);first[exact ed|exact en|exact et|exact el|exact eg|exact eh|exact inputs].
 - assert (E:derives K(compatible(node(Application bit))outer)) by (eapply same_kind;[exact m|destruct bit;eapply and_left;exact C]).
   destruct outer;try solve[apply false_elim;exact E];eapply (go K f bit s mv);first[exact ed|exact en|exact et|exact el|exact eg|exact eh|exact inputs].
Qed.
End ArithmeticFusedOccurrenceCopyActiveOrigin.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveOrigin.at_node.
