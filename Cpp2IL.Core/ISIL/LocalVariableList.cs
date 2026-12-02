using System;
using System.Collections;
using System.Collections.Generic;

namespace Cpp2IL.Core.ISIL;

/// <summary>
/// (BDSP 2026-12-02) A method's locals: a list (order kept, duplicates allowed, as before) that also counts its members, so
/// Contains is O(1). Passes asked List.Contains per candidate - quadratic on a static constructor with 100,000 locals.
/// </summary>
public sealed class LocalVariableList : IList<LocalVariable>, IReadOnlyList<LocalVariable>
{
    private readonly List<LocalVariable> _items = [];
    private readonly Dictionary<LocalVariable, int> _counts = new(ReferenceEqualityComparer.Instance);

    public LocalVariableList() { }
    public LocalVariableList(IEnumerable<LocalVariable> items) => AddRange(items);

    public static implicit operator LocalVariableList(List<LocalVariable> items) => new(items);

    private void Counted(LocalVariable item, int delta)
    {
        var count = _counts.GetValueOrDefault(item) + delta;
        if (count == 0) _counts.Remove(item);
        else _counts[item] = count;
    }

    public LocalVariable this[int index]
    {
        get => _items[index];
        set { Counted(_items[index], -1); _items[index] = value; Counted(value, 1); }
    }

    public int Count => _items.Count;
    public bool IsReadOnly => false;

    public void Add(LocalVariable item) { _items.Add(item); Counted(item, 1); }

    public void AddRange(IEnumerable<LocalVariable> items) { foreach (var item in items) Add(item); }

    public void Insert(int index, LocalVariable item) { _items.Insert(index, item); Counted(item, 1); }

    public bool Contains(LocalVariable item) => item != null && _counts.ContainsKey(item);

    public int IndexOf(LocalVariable item) => _items.IndexOf(item);

    public bool Remove(LocalVariable item)
    {
        if (item == null || !_counts.ContainsKey(item)) return false;
        _items.Remove(item);
        Counted(item, -1);
        return true;
    }

    public void RemoveAt(int index) { Counted(_items[index], -1); _items.RemoveAt(index); }

    public int RemoveAll(Predicate<LocalVariable> match)
    {
        var removed = _items.RemoveAll(match);
        if (removed > 0)
        {
            _counts.Clear();
            foreach (var item in _items) Counted(item, 1);
        }
        return removed;
    }

    /// <summary>Removes the first <c>times</c> occurrences of each local (what that many Remove calls would remove), in one pass.</summary>
    public void RemoveEach(IReadOnlyDictionary<LocalVariable, int> times)
    {
        if (times.Count == 0) return;
        var left = new Dictionary<LocalVariable, int>(ReferenceEqualityComparer.Instance);
        foreach (var (item, count) in times) left[item] = count;
        _items.RemoveAll(item => left.TryGetValue(item, out var count) && count > 0 && (left[item] = count - 1) >= 0);
        _counts.Clear();
        foreach (var item in _items) Counted(item, 1);
    }

    public void Clear() { _items.Clear(); _counts.Clear(); }

    public void CopyTo(LocalVariable[] array, int arrayIndex) => _items.CopyTo(array, arrayIndex);

    public List<LocalVariable>.Enumerator GetEnumerator() => _items.GetEnumerator();
    IEnumerator<LocalVariable> IEnumerable<LocalVariable>.GetEnumerator() => _items.GetEnumerator();
    IEnumerator IEnumerable.GetEnumerator() => _items.GetEnumerator();
}
