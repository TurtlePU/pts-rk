(** Seal the tagger at the literal node emitted by the replay, using exactly
    its serialized premise keys. The conversion equality key stays in the
    node although only its typing child contributes subject tags. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagInduction TagInductionRules TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Definition full k (a v:env):=TaggedReplay.full k a a(v 0)(v 2).
Definition marks k (a v:env):=TaggedReplay.labels k a a(v 1)(v 3).
Definition key k a ps:=RuleGraph.digit(TaggedReplay.instruction k)a ps.
Definition reg k a ps (v:env):=TagInductionRules.decorate k
 (TagInduction.registers(RuleGraph.label(TaggedReplay.instruction k)a)(TaggedReplay.params k a)ps)
 (v 0)(v 1)(v 2)(v 3).
Definition child G W H ps i (v:env) j:=RuleStorage.ready G W H(nth i ps Zero)(v j)(v(S j)).
Definition prior G W H k ps v:Type:=match k with
 |sort_case|variable_case=>unit
 |product_case|application_case=>(child G W H ps 0 v 0*child G W H ps 1 v 2)%type
 |lambda_case=>(child G W H ps 0 v 0*child G W H ps 2 v 2)%type
 |conversion_case=>child G W H ps 0 v 0 end.
Lemma exact_key k a ps v (arity:length ps=kids k):SubjectTags.node k(reg k a ps v)=key k a ps.
Proof. unfold reg,key,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node;rewrite TagInductionRules.same_node,TagInduction.literal_node;[destruct k;reflexivity|destruct k;reflexivity|exact arity]. Qed.
Lemma literal k a ps v:SubjectTags.data k(reg k a ps v)=full k a v /\ SubjectTags.marks k(reg k a ps v)=marks k a v.
Proof. destruct k;split;reflexivity. Qed.
Lemma previous G W H k a ps v (children:prior G W H k ps v):RuleStorage.previous G W H k(reg k a ps v).
Proof. destruct k;exact children. Qed.
Definition fields W H k a ps v:=TagPackets.ready_formula W H(key k a ps)(full k a v)(marks k a v).
Lemma seal G W R H k a ps v (arity:length ps=kids k)
 (table:derives G(SubjectTags.model(Storage.ceiling W)H))
 (proof:derives G(fact R(Succ W)Tree[key k a ps;RuleGraph.label(TaggedReplay.instruction k)a]))
 (children:prior G W H k ps v):derives G(fields W H k a ps v).
Proof.
 pose(fit:=Workspace.field _ _ _ _ _ 0 proof).
 assert(cost:derives G(Le(SubjectTags.node k(reg k a ps v))W))by(rewrite exact_key by exact arity;exact fit).
 destruct(RuleStorage.seal G W H k(reg k a ps v)table cost(previous _ _ _ _ _ _ _ children))as [r pd pm].
 destruct(literal k a ps v)as [f m].
 unfold fields,TagPackets.ready_formula;rewrite (exact_key k a ps v arity) in r,pd,pm;rewrite f,m in r;rewrite f in pd;rewrite m in pm.
 exact(and_intro _ _ _ r(and_intro _ _ _ pd pm)).
Qed.
Print Assumptions seal.
