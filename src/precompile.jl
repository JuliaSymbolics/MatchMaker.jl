PrecompileTools.@setup_workload begin
    @syms x y z a b s h(a, b)
    a_slot, b_slot = slot(a), slot(b)
    ordered_pattern = h(a_slot, b_slot)
    ac_pattern = a_slot + segment(s)
    ordered_subject = h(x, y)
    ac_subject = x + y + z
    template = (a_slot + b_slot) => (a_slot * b_slot)
    rewrite_subject = h(x + y, y + z)

    PrecompileTools.@compile_workload begin
        ordered = compile_pattern(ordered_pattern)
        ac = compile_pattern(ac_pattern)
        match(ordered, ordered_subject)
        match(ac, ac_subject)
        eachmatch(Returns(false), ordered, ordered_subject)
        eachmatch(Returns(false), ac, ac_subject)
        rule = mmrule(template)
        workspace = RuleWorkspace(RuleSet([rule]))
        rewrite(workspace, rewrite_subject)
    end
end
