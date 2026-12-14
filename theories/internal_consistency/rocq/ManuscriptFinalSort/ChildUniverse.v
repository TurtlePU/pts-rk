(** Compare a selected universe at a binder using the original context
    inside its physical typing child. *)
From Stdlib Require Import List.
From ManuscriptFinalSort Require Universe.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptHeightEquality Require Formation TraceEntry Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticModelCarrier
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row e op xs:=(fact(e 21)(Succ(e 20))op xs).
Local Abbreviation U:=(unary TSort).
Theorem from_typing G(e:env)tags d C s T p n u i x g(world:Agreement.trace G e tags)
 (depth:derives G(row e Natural[d;n]))(context:derives G(row e Context[n;C]))
 (number:derives G(row e Natural[u;i]))(tree:derives G(row e Tree[p;tj d C s T]))
 (strict:derives G(Le(Succ p)(e 8)))(choice:FormationChoice.selected G e tags d C(U u)x g):
 derives G(And(Eq x(U u))(Eq g Zero)).
Proof.
 pose(ent:=Agreement.entry _ _ _ world). pose(raw:=and_left _ _ _(and_left _ _ _ ent)).
 pose(width:=Formation.original_width _ _ _ (and_left _ _ _ ent)(and_left _ _ _(and_right _ _ _(and_right _ _ _ ent)))).
 pose(dn:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ width raw(Resources.original _ _ (and_left _ _ _(and_right _ _ _ ent)))depth).
 apply(Universe.compare _ e _ _ _ _ _ _ n world dn choice).
 pose(ctx:=ArithmeticTypedSourceContextOrigin.present G(e 20)(e 21)p ArithmeticTypedSourceContextOrigin.type_case d C(pair_term s T)raw tree).
   eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ ctx).
   intros J f c m smaller saved;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename.
   pose proof(m _ ent)as entry;rewrite TraceEntry.entry_ren in entry.
   apply(Universe.canonical J(act f e)(rename_term f d)(rename_term f C)(rename_term f n)(rename_term f u)(rename_term f i)c entry).
   + pose proof(m _ depth)as h;rewrite fact_rename in h;exact h.
   + pose proof(m _ context)as h;rewrite fact_rename in h;exact h.
   + left;pose proof(m _ number)as h;rewrite fact_rename in h;exact h.
   + exact saved.
   + exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ smaller)(m _ strict)).
Qed.
Print Assumptions from_typing.
