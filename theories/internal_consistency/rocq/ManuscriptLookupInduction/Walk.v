(** Lookup at an original physical occurrence. The input checker and the
    segment are shared for every recursive query. *)
From ManuscriptLookupInduction Require Query Child Cases.
From ManuscriptFormationOperator Require Reserve.
From SourceInduction Require Import Assembler.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation row e op xs:=(fact(e 1)(Succ(e 0))op xs).

Theorem at_request G e c k d D v p l i z ix X
 (raw:certificate G e)(segment:derives G(frame e))
 (tree:derives G(source e c(Query.Origin.form k d D v)))
 (req:derives G(request 814 e c p l i z))(z_fits:derives G(Le z(e 3)))
 (lookup:derives G(row e Lookup[D;ix;X])):derives G(Reserve.typed z d D X c).
Proof.
 assert(env:assumptions G ambient e)by(unfold assumptions,ambient;rewrite frame_sub;exact segment).
 pose proof(tree_with_prior G Query.schema ambient e c _ Query.small Cases.all_rules env raw tree)as sv.
 rewrite Query.at_env in sv;exact(Child.read _ _ _ k _ _ _ _ _ _ _ _ _ tree sv req z_fits lookup).
Qed.

Theorem at_typing_request G e c d D t A p l i z ix X
 (raw:certificate G e)(segment:derives G(frame e))(tree:derives G(row e Tree[c;tj d D t A]))
 (req:derives G(request 814 e c p l i z))(z_fits:derives G(Le z(e 3)))
 (lookup:derives G(row e Lookup[D;ix;X])):derives G(Reserve.typed z d D X c).
Proof. exact(at_request G e c Query.Origin.type_case d D(pair_term t A)p l i z ix X raw segment tree req z_fits lookup). Qed.

Theorem at_typing G e c d D t A p l i z ix X
 (raw:certificate G e)(segment:derives G(frame e))(tree:derives G(row e Tree[c;tj d D t A]))
 (bits:derives G(binary_row(e 0)(e 1)c p l))(start_fits:derives G(Le(index 814(e 6)l)i))
 (end_fits:derives G(Le i(e 2)))(z_fits:derives G(Le z(e 3)))(dig:derives G(digit(e 5)(e 4)i z))
 (lookup:derives G(row e Lookup[D;ix;X])):derives G(Reserve.typed z d D X c).
Proof. exact(at_typing_request G e c d D t A p l i z ix X raw segment tree
 (and_intro _ _ _ bits(and_intro _ _ _ start_fits(and_intro _ _ _ end_fits dig)))z_fits lookup). Qed.

Theorem run G e c d D p l i z ix X
 (raw:certificate G e)(segment:derives G(frame e))(tree:derives G(row e Tree[c;cj d D]))
 (bits:derives G(binary_row(e 0)(e 1)c p l))(start_fits:derives G(Le(index 814(e 6)l)i))
 (end_fits:derives G(Le i(e 2)))(z_fits:derives G(Le z(e 3)))(dig:derives G(digit(e 5)(e 4)i z))
 (lookup:derives G(row e Lookup[D;ix;X])):derives G(Reserve.typed z d D X c).
Proof. exact(at_request G e c Query.Origin.wf_case d D Zero p l i z ix X raw segment tree
 (and_intro _ _ _ bits(and_intro _ _ _ start_fits(and_intro _ _ _ end_fits dig)))z_fits lookup). Qed.
Print Assumptions run.
Print Assumptions at_typing_request.
Print Assumptions at_typing.
